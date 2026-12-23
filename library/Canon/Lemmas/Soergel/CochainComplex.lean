import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Canon.Lemmas.Soergel.Hochschild
import Canon.Soergel.Rouquier

/-!
# Complexes of graded bimodules and the cochain complexes of Mathlib

A complex of graded bimodules over the polynomial ring is recorded as one bigraded module with a
differential. This file relates it, and the homology groups built from it, to the cochain
complexes of Mathlib.

* The part of a fixed internal degree of a complex of graded bimodules is a cochain complex of
  modules over the ground ring (`Soergel.BimoduleComplex.strand`), and a homotopy equivalence of
  complexes of graded bimodules restricts to a homotopy equivalence of these cochain complexes.
* The grading shift becomes the shift of cochain complexes
  (`Soergel.BimoduleComplex.strandShiftIso`), and the cone of a homomorphism of homological
  degree one becomes the mapping cone (`Soergel.BimoduleComplex.strandConeIso`).
* The Koszul cochains of a fixed internal and homological degree form a cochain complex
  (`Soergel.BimoduleComplex.koszulComplex`), whose homology is the Hochschild cohomology.
* The Hochschild cohomology groups of a fixed internal and Hochschild degree form a cochain
  complex (`Soergel.BimoduleComplex.hochschildComplex`), whose homology is the triply graded
  homology.
-/

open CategoryTheory

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- A homomorphism of bimodules of homological degree `q`, from the part of bidegree `(a, b)`
to the part of bidegree `(a, c)` with `c = b + q`. -/
def homPiece {M N : BimoduleComplex k n} {q : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N q f) (a b c : ℤ) (hc : b + q = c) : M.piece a b →ₗ[k] N.piece a c :=
  f.restrict (fun m hm => by
    have h := hf.2.2 a b m hm
    rwa [hc] at h)

/-- The part of internal degree `a` of a complex of graded bimodules, as a cochain complex of
modules over the ground ring: in degree `b` it is `M.piece a b`, with the restriction of the
differential of `M`. -/
def strand (M : BimoduleComplex k n) (a : ℤ) : CochainComplex (ModuleCat k) ℤ where
  X b := ModuleCat.of k (M.piece a b)
  d i j := if h : i + 1 = j then ModuleCat.ofHom (homPiece M.isHom_d a i j h) else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j l hij hjl := by
    have hij' : i + 1 = j := hij
    have hjl' : j + 1 = l := hjl
    rw [dif_pos hij', dif_pos hjl']
    ext m
    exact M.d_d_apply m

/-- A homomorphism of bimodules of homological degree `q` as a morphism between the terms of
the cochain complexes of a fixed internal degree. -/
def strandHom {M N : BimoduleComplex k n} {q : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N q f) (a i j : ℤ) (h : i + q = j) : (M.strand a).X i ⟶ (N.strand a).X j :=
  ModuleCat.ofHom (homPiece hf a i j h)

/-- The differential of the part of internal degree `a`, between consecutive degrees, is the
morphism induced by the differential of the complex of bimodules. -/
theorem strand_d (M : BimoduleComplex k n) (a i j : ℤ) (h : i + 1 = j) :
    (M.strand a).d i j = strandHom M.isHom_d a i j h :=
  dif_pos h

/-- A chain map of complexes of graded bimodules restricts to a morphism of the cochain complexes
of a fixed internal degree. -/
def strandMap {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N 0 f) (hd : f ∘ₗ M.d = N.d ∘ₗ f) (a : ℤ) :
    M.strand a ⟶ N.strand a where
  f b := strandHom hf a b b (add_zero b)
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    rw [strand_d _ _ _ _ hij', strand_d _ _ _ _ hij']
    ext m
    apply Subtype.ext
    change N.d (f (Subtype.val m)) = f (M.d (Subtype.val m))
    exact (LinearMap.congr_fun hd (Subtype.val m)).symm

/-- The components of the restriction of a chain map to a fixed internal degree are the morphisms
induced by the underlying homomorphism. -/
theorem strandMap_f {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N 0 f) (hd : f ∘ₗ M.d = N.d ∘ₗ f) (a b : ℤ) :
    (strandMap hf hd a).f b = strandHom hf a b b (add_zero b) := rfl

/-- A homotopy between `g ∘ f` and the identity restricts to a homotopy of Mathlib between the
restrictions to a fixed internal degree. -/
def strandHomotopy {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] M.carrier} {h : M.carrier →ₗ[k] M.carrier}
    (hf : M.IsHom N 0 f) (hdf : f ∘ₗ M.d = N.d ∘ₗ f) (hg : N.IsHom M 0 g)
    (hdg : g ∘ₗ N.d = M.d ∘ₗ g) (hh : M.IsHom M (-1) h)
    (e : g ∘ₗ f - LinearMap.id = M.d ∘ₗ h + h ∘ₗ M.d) (a : ℤ) :
    Homotopy (strandMap hf hdf a ≫ strandMap hg hdg a) (𝟙 (M.strand a)) where
  hom i j := if hij : i + -1 = j then strandHom hh a i j hij else 0
  zero i j hij := by
    have : ¬ (i + -1 = j) := fun h' => hij (by simp only [ComplexShape.up_Rel]; omega)
    exact dif_neg this
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]
    rw [dif_pos (show i + 1 + -1 = i by omega), dif_pos (show i + -1 = i - 1 by omega),
      strand_d _ _ _ _ rfl, strand_d _ _ _ _ (show i - 1 + 1 = i by omega),
      HomologicalComplex.comp_f, strandMap_f, strandMap_f, HomologicalComplex.id_f]
    ext m
    have e' := LinearMap.congr_fun e (Subtype.val m)
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe,
      id_eq, LinearMap.add_apply] at e'
    rw [sub_eq_iff_eq_add] at e'
    apply Subtype.ext
    change g (f (Subtype.val m)) =
      h (M.d (Subtype.val m)) + M.d (h (Subtype.val m)) + Subtype.val m
    rw [e']
    abel

/-- Homotopy equivalent complexes of graded bimodules have, in every internal degree, homotopy
equivalent cochain complexes of modules over the ground ring, in the sense of Mathlib. -/
theorem HomotopyEquivalent.nonempty_homotopyEquiv_strand {M N : BimoduleComplex k n}
    (h : M.HomotopyEquivalent N) (a : ℤ) :
    Nonempty (HomotopyEquiv (M.strand a) (N.strand a)) := by
  obtain ⟨f, g, s, s', hf, hdf, hg, hdg, hs, hs', e, e'⟩ := h
  exact ⟨{ hom := strandMap hf hdf a
           inv := strandMap hg hdg a
           homotopyHomInvId := strandHomotopy hf hdf hg hdg hs e a
           homotopyInvHomId := strandHomotopy hg hdg hf hdf hs' e' a }⟩

/-- The part of bidegree `(a, b)` does not depend on the way the homological degree is
written. -/
def pieceCongr (M : BimoduleComplex k n) (a : ℤ) {b b' : ℤ} (h : b = b') :
    M.piece a b ≃ₗ[k] M.piece a b' :=
  LinearEquiv.ofEq _ _ (by rw [h])

/-- The part of internal degree `a` of the shifted complex `M.shift s t` is the shift by `-t`,
in the sense of Mathlib, of the part of internal degree `a - s` of `M`: the terms are moved by
`t` and the differential is multiplied by `(-1)^t`. -/
def strandShiftIso (M : BimoduleComplex k n) (s t a : ℤ) :
    (M.shift s t).strand a ≅ (M.strand (a - s))⟦-t⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (M.pieceCongr (a - s) (sub_eq_add_neg i t)).toModuleIso)
    (fun i j hij => by
      have hij' : i + 1 = j := hij
      ext m
      apply Subtype.ext
      rw [CochainComplex.shiftFunctor_obj_d', strand_d _ _ _ _ (show i + -t + 1 = j + -t by omega),
        strand_d _ _ _ _ hij']
      change (((-t).negOnePow : ℤˣ) : ℤ) • M.d (Subtype.val m) =
        ((t.negOnePow : ℤ) : k) • M.d (Subtype.val m)
      rw [Int.negOnePow_neg, Int.cast_smul_eq_zsmul])

section Cone

open CochainComplex HomComplex

variable (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
  (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (a : ℤ)

/-- A homomorphism `f` of homological degree one with `d ∘ f + f ∘ d = 0`, as a morphism of
cochain complexes from the shift by `-1` of the part of internal degree `a` of `A` to the part
of internal degree `a` of `B`. -/
def strandConeMap : (A.strand a)⟦(-1 : ℤ)⟧ ⟶ B.strand a where
  f i := strandHom hf a (i + -1) i (by omega)
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    ext m
    apply Subtype.ext
    rw [CochainComplex.shiftFunctor_obj_d', strand_d _ _ _ _ (show i + -1 + 1 = j + -1 by omega),
      strand_d _ _ _ _ hij']
    change B.d (f (Subtype.val m)) = f ((((-1 : ℤ).negOnePow : ℤˣ) : ℤ) • A.d (Subtype.val m))
    have h := LinearMap.congr_fun hd (Subtype.val m)
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.zero_apply] at h
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
      map_neg]
    exact eq_neg_of_add_eq_zero_left h

/-- The first component of an element of the cone, in a given bidegree. -/
def strandConeFst (p q : ℤ) (h : p = q) :
    (cone A B f hf hd).piece a p →ₗ[k] A.piece a q :=
  (LinearMap.fst k A.carrier B.carrier).restrict (fun m hm => by
    have hm' : m ∈ (A.piece a p).prod (B.piece a p) := hm
    rw [← h]
    exact hm'.1)

/-- The second component of an element of the cone, in a given bidegree. -/
def strandConeSnd (p : ℤ) : (cone A B f hf hd).piece a p →ₗ[k] B.piece a p :=
  (LinearMap.snd k A.carrier B.carrier).restrict (fun m hm => by
    have hm' : m ∈ (A.piece a p).prod (B.piece a p) := hm
    exact hm'.2)

/-- The inclusion of the first summand of the cone, in a given bidegree. -/
def strandConeInl (p q : ℤ) (h : p = q) :
    A.piece a q →ₗ[k] (cone A B f hf hd).piece a p :=
  (LinearMap.inl k A.carrier B.carrier).restrict (fun m hm => by
    change _ ∈ (A.piece a p).prod (B.piece a p)
    rw [h]
    exact ⟨hm, Submodule.zero_mem _⟩)

/-- The inclusion of the second summand of the cone, in a given bidegree. -/
def strandConeInr (p : ℤ) : B.piece a p →ₗ[k] (cone A B f hf hd).piece a p :=
  (LinearMap.inr k A.carrier B.carrier).restrict (fun m hm => by
    change _ ∈ (A.piece a p).prod (B.piece a p)
    exact ⟨Submodule.zero_mem _, hm⟩)

/-- The first component of the cone, as a morphism to the shifted complex of `A`. -/
def strandConeFstHom (p q : ℤ) (h : p + 1 = q) :
    ((cone A B f hf hd).strand a).X p ⟶ ((A.strand a)⟦(-1 : ℤ)⟧).X q :=
  ModuleCat.ofHom (strandConeFst A B f hf hd a p (q + -1) (by omega))

/-- The second component of the cone, as a morphism to the complex of `B`. -/
def strandConeSndHom (p : ℤ) : ((cone A B f hf hd).strand a).X p ⟶ (B.strand a).X p :=
  ModuleCat.ofHom (strandConeSnd A B f hf hd a p)

/-- The inclusion of the first summand of the cone, as a morphism from the shifted complex of
`A`. -/
def strandConeInlHom (p q : ℤ) (h : p + 1 = q) :
    ((A.strand a)⟦(-1 : ℤ)⟧).X q ⟶ ((cone A B f hf hd).strand a).X p :=
  ModuleCat.ofHom (strandConeInl A B f hf hd a p (q + -1) (by omega))

/-- The inclusion of the second summand of the cone, as a morphism from the complex of `B`. -/
def strandConeInrHom (p : ℤ) : (B.strand a).X p ⟶ ((cone A B f hf hd).strand a).X p :=
  ModuleCat.ofHom (strandConeInr A B f hf hd a p)

/-- In the cone, the inclusion of the first summand followed by the first component is the
identity. -/
@[reassoc]
theorem strandConeInlHom_fst (p q : ℤ) (h : p + 1 = q) :
    strandConeInlHom A B f hf hd a p q h ≫ strandConeFstHom A B f hf hd a p q h = 𝟙 _ := by
  ext m
  rfl

/-- In the cone, the inclusion of the first summand followed by the second component is zero. -/
@[reassoc]
theorem strandConeInlHom_snd (p q : ℤ) (h : p + 1 = q) :
    strandConeInlHom A B f hf hd a p q h ≫ strandConeSndHom A B f hf hd a p = 0 := by
  ext m
  rfl

/-- In the cone, the inclusion of the second summand followed by the first component is zero. -/
@[reassoc]
theorem strandConeInrHom_fst (p q : ℤ) (h : p + 1 = q) :
    strandConeInrHom A B f hf hd a p ≫ strandConeFstHom A B f hf hd a p q h = 0 := by
  ext m
  rfl

/-- In the cone, the inclusion of the second summand followed by the second component is the
identity. -/
@[reassoc]
theorem strandConeInrHom_snd (p : ℤ) :
    strandConeInrHom A B f hf hd a p ≫ strandConeSndHom A B f hf hd a p = 𝟙 _ := by
  ext m
  rfl

/-- Every element of the cone is the sum of its two components: the two projections followed by the
two inclusions add up to the identity. -/
theorem strandConeFstHom_inl_add (p q : ℤ) (h : p + 1 = q) :
    strandConeFstHom A B f hf hd a p q h ≫ strandConeInlHom A B f hf hd a p q h +
      strandConeSndHom A B f hf hd a p ≫ strandConeInrHom A B f hf hd a p = 𝟙 _ := by
  ext m
  apply Subtype.ext
  change ((Subtype.val m).1, (0 : B.carrier)) + ((0 : A.carrier), (Subtype.val m).2) =
    (Subtype.val m : A.carrier × B.carrier)
  rw [Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- The first component of the cone anticommutes with the differentials: it carries the differential
of the cone to minus the differential of the shifted complex of `A`. -/
theorem strandConeFstHom_d (p q r : ℤ) (h : p + 1 = q) (h' : q + 1 = r) :
    strandConeFstHom A B f hf hd a p q h ≫ ((A.strand a)⟦(-1 : ℤ)⟧).d q r =
      -(((cone A B f hf hd).strand a).d p q ≫ strandConeFstHom A B f hf hd a q r h') := by
  ext m
  apply Subtype.ext
  rw [CochainComplex.shiftFunctor_obj_d', strand_d _ _ _ _ (show q + -1 + 1 = r + -1 by omega),
    strand_d _ _ _ _ h]
  change (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) • A.d (Subtype.val m).1 = -(A.d (Subtype.val m).1)
  rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]

/-- The second component of the differential of the cone: it is the map `f` applied to the first
component plus the differential of `B` applied to the second component. -/
theorem strandConeFstHom_map_add (p q : ℤ) (h : p + 1 = q) :
    strandConeFstHom A B f hf hd a p q h ≫ (strandConeMap A B f hf hd a).f q +
      strandConeSndHom A B f hf hd a p ≫ (B.strand a).d p q =
      ((cone A B f hf hd).strand a).d p q ≫ strandConeSndHom A B f hf hd a q := by
  ext m
  apply Subtype.ext
  rw [strand_d _ _ _ _ h, strand_d _ _ _ _ h]
  rfl

/-- The comparison isomorphism between the part of bidegree `(a, p)` of the cone and the term of
degree `p` of the mapping cone of Mathlib. -/
def strandConeXIso (p : ℤ) :
    ((cone A B f hf hd).strand a).X p ≅ (mappingCone (strandConeMap A B f hf hd a)).X p where
  hom := strandConeFstHom A B f hf hd a p (p + 1) rfl ≫
      (mappingCone.inl (strandConeMap A B f hf hd a)).v (p + 1) p (by omega) +
    strandConeSndHom A B f hf hd a p ≫ (mappingCone.inr (strandConeMap A B f hf hd a)).f p
  inv := (mappingCone.fst (strandConeMap A B f hf hd a)).1.v p (p + 1) rfl ≫
      strandConeInlHom A B f hf hd a p (p + 1) rfl +
    (mappingCone.snd (strandConeMap A B f hf hd a)).v p p (add_zero p) ≫
      strandConeInrHom A B f hf hd a p
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_fst_v_assoc,
      mappingCone.inr_f_snd_v_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    exact strandConeFstHom_inl_add A B f hf hd a p (p + 1) rfl
  inv_hom_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      strandConeInlHom_fst_assoc, strandConeInlHom_snd_assoc, strandConeInrHom_fst_assoc,
      strandConeInrHom_snd_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    exact mappingCone.id_X _ p (p + 1) rfl

/-- The part of internal degree `a` of the cone `(A → B)` of a homomorphism `f` of homological
degree one is the mapping cone, in the sense of Mathlib, of the morphism of cochain complexes
that `f` gives from the shift by `-1` of the part of internal degree `a` of `A` to the part of
internal degree `a` of `B`. -/
def strandConeIso :
    (cone A B f hf hd).strand a ≅ mappingCone (strandConeMap A B f hf hd a) :=
  HomologicalComplex.Hom.isoOfComponents (strandConeXIso A B f hf hd a) (fun p q hpq => by
    have hpq' : p + 1 = q := hpq
    subst hpq'
    refine mappingCone.ext_to _ (p + 1) (p + 1 + 1) rfl ?_ ?_
    · simp only [strandConeXIso, Preadditive.add_comp, Category.assoc,
        mappingCone.d_fst_v _ p (p + 1) (p + 1 + 1) rfl rfl, Preadditive.comp_neg,
        mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc, Limits.zero_comp,
        Limits.comp_zero, add_zero, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
        Category.comp_id, Preadditive.comp_add]
      rw [strandConeFstHom_d A B f hf hd a p (p + 1) (p + 1 + 1) rfl rfl, neg_neg, neg_zero,
        add_zero]
    · simp only [strandConeXIso, Preadditive.add_comp, Category.assoc,
        mappingCone.d_snd_v _ p (p + 1) rfl, Preadditive.comp_add,
        mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
        mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, Limits.zero_comp,
        Limits.comp_zero, add_zero, zero_add, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v,
        Category.comp_id]
      exact strandConeFstHom_map_add A B f hf hd a p (p + 1) rfl)

end Cone

/-- The homology of a short complex of modules is the kernel of the second map modulo the image
of the first one. -/
theorem nonempty_homology_linearEquiv {A B C : ModuleCat k} (f : A ⟶ B) (g : B ⟶ C)
    (w : f ≫ g = 0) :
    Nonempty ((ShortComplex.mk f g w).homology ≃ₗ[k]
      (↥(LinearMap.ker g.hom) ⧸
        (LinearMap.range f.hom).submoduleOf (LinearMap.ker g.hom))) := by
  have e := (ShortComplex.mk f g w).moduleCatHomologyIso.toLinearEquiv
  have h : LinearMap.range (ShortComplex.mk f g w).moduleCatToCycles =
      (LinearMap.range f.hom).submoduleOf (LinearMap.ker g.hom) :=
    LinearMap.range_codRestrict _ _ _
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ h)⟩

/-- The homology in degree `b` of a cochain complex of modules indexed by the integers is the
kernel of the differential out of degree `b` modulo the image of the differential into it. -/
theorem nonempty_homology_linearEquiv_of_cochainComplex (K : CochainComplex (ModuleCat k) ℤ)
    (b : ℤ) :
    Nonempty (K.homology b ≃ₗ[k]
      (↥(LinearMap.ker (K.d b (b + 1)).hom) ⧸
        (LinearMap.range (K.d (b - 1) b).hom).submoduleOf
          (LinearMap.ker (K.d b (b + 1)).hom))) := by
  have e : K.homology b ≅ (K.sc' (b - 1) b (b + 1)).homology :=
    ShortComplex.homologyMapIso (K.isoSc' (b - 1) b (b + 1) (by simp) (by simp))
  obtain ⟨e'⟩ :=
    nonempty_homology_linearEquiv (K.d (b - 1) b) (K.d b (b + 1)) (K.d_comp_d _ _ _)
  exact ⟨e.toLinearEquiv.trans e'⟩

/-- The maps of a quotient by kernel and range only depend on the two linear maps. -/
theorem nonempty_linearEquiv_of_eq {A B C : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] {f f' : A →ₗ[k] B}
    {g g' : B →ₗ[k] C} (hf : f = f') (hg : g = g') :
    Nonempty ((↥(LinearMap.ker g) ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[k]
      (↥(LinearMap.ker g') ⧸ (LinearMap.range f').submoduleOf (LinearMap.ker g'))) := by
  subst hf hg
  exact ⟨LinearEquiv.refl _ _⟩

/-- The Hochschild cohomology groups of the terms of a complex of graded bimodules, in a fixed
internal degree `a` and Hochschild degree `j`, as a cochain complex of modules over the ground
ring: in degree `b` it is `M.hochschildCohomology a j b`, with the maps induced by the
differential of `M`. -/
def hochschildComplex (M : BimoduleComplex k n) (a j : ℤ) : CochainComplex (ModuleCat k) ℤ where
  X b := ModuleCat.of k (M.hochschildCohomology a j b)
  d b b' := if h : b + 1 = b' then ModuleCat.ofHom (M.hochschildMap a j b b' h) else 0
  shape b b' hb := dif_neg hb
  d_comp_d' b b' b'' hb hb' := by
    have h : b + 1 = b' := hb
    have h' : b' + 1 = b'' := hb'
    rw [dif_pos h, dif_pos h']
    ext x
    exact M.hochschildMap_hochschildMap a j b b' b'' h h' x

/-- The differential of the complex of Hochschild cohomology groups, between consecutive degrees, is
the map induced by the differential of the complex of bimodules. -/
theorem hochschildComplex_d (M : BimoduleComplex k n) (a j b b' : ℤ) (h : b + 1 = b') :
    ((M.hochschildComplex a j).d b b').hom = M.hochschildMap a j b b' h := by
  change (if h : b + 1 = b' then ModuleCat.ofHom (M.hochschildMap a j b b' h) else 0).hom = _
  rw [dif_pos h]
  rfl

/-- The Koszul differential from the cochains of Hochschild degree `j` to those of Hochschild
degree `j' = j + 1`. -/
def koszulDPiece (M : BimoduleComplex k n) (a b j j' : ℤ) (h : j + 1 = j') :
    M.hochschildCochain a j b →ₗ[k] M.hochschildCochain a j' b :=
  M.koszulD.restrict (fun _ hφ => M.koszulD_mem_hochschildCochain h hφ)

/-- The Koszul cochains of a complex of graded bimodules, in a fixed internal degree `a` and
homological degree `b`, as a cochain complex of modules over the ground ring: in degree `j` it
is `M.hochschildCochain a j b`, with the Koszul differential. -/
def koszulComplex (M : BimoduleComplex k n) (a b : ℤ) : CochainComplex (ModuleCat k) ℤ where
  X j := ModuleCat.of k (M.hochschildCochain a j b)
  d j j' := if h : j + 1 = j' then ModuleCat.ofHom (M.koszulDPiece a b j j' h) else 0
  shape j j' hj := dif_neg hj
  d_comp_d' j j' j'' hj hj' := by
    have h : j + 1 = j' := hj
    have h' : j' + 1 = j'' := hj'
    rw [dif_pos h, dif_pos h']
    ext φ
    exact congrFun (M.koszulD_koszulD φ) _

/-- The differential of the complex of Koszul cochains, between consecutive degrees, is the Koszul
differential. -/
theorem koszulComplex_d (M : BimoduleComplex k n) (a b j j' : ℤ) (h : j + 1 = j') :
    ((M.koszulComplex a b).d j j').hom = M.koszulDPiece a b j j' h := by
  change (if h : j + 1 = j' then ModuleCat.ofHom (M.koszulDPiece a b j j' h) else 0).hom = _
  rw [dif_pos h]
  rfl

/-- The differential of the complex of Koszul cochains, between consecutive degrees, applied to a
cochain, is the Koszul differential of that cochain. -/
theorem koszulComplex_d_apply (M : BimoduleComplex k n) (a b j j' : ℤ) (h : j + 1 = j')
    (φ : (M.koszulComplex a b).X j) :
    ((M.koszulComplex a b).d j j').hom φ = M.koszulDPiece a b j j' h φ :=
  LinearMap.congr_fun (M.koszulComplex_d a b j j' h) φ

/-- A Koszul cocycle is the same as a cochain in the kernel of the Koszul differential. -/
def hochschildCocycleEquiv (M : BimoduleComplex k n) (a j b : ℤ) :
    M.hochschildCocycle a j b ≃ₗ[k] LinearMap.ker ((M.koszulComplex a b).d j (j + 1)).hom where
  toFun φ := ⟨(⟨φ.1, (Submodule.mem_inf.mp φ.2).1⟩ : M.hochschildCochain a j b),
    LinearMap.mem_ker.mpr ((M.koszulComplex_d_apply a b j (j + 1) rfl _).trans
      (Subtype.ext (LinearMap.mem_ker.mp (Submodule.mem_inf.mp φ.2).2)))⟩
  invFun ψ := ⟨(ψ.1 : M.hochschildCochain a j b).1,
    Submodule.mem_inf.mpr ⟨(ψ.1 : M.hochschildCochain a j b).2, LinearMap.mem_ker.mpr
      (congrArg Subtype.val ((M.koszulComplex_d_apply a b j (j + 1) rfl ψ.1).symm.trans
        (LinearMap.mem_ker.mp ψ.2)))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Hochschild cohomology of a term of a complex of graded bimodules is the homology, in the
sense of Mathlib, of the cochain complex of its Koszul cochains. -/
theorem hochschildCohomology_nonempty_linearEquiv_homology (M : BimoduleComplex k n)
    (a j b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k] (M.koszulComplex a b).homology j) := by
  obtain ⟨e⟩ := nonempty_homology_linearEquiv_of_cochainComplex (M.koszulComplex a b) j
  refine ⟨(Submodule.Quotient.equiv _ _ (M.hochschildCocycleEquiv a j b) ?_).trans e.symm⟩
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨χ, hχ, hχφ⟩ := hφ
    refine ⟨(⟨χ, hχ⟩ : M.hochschildCochain a (j - 1) b), ?_⟩
    exact (M.koszulComplex_d_apply a b (j - 1) j (sub_add_cancel j 1) _).trans (Subtype.ext hχφ)
  · rintro ⟨χ, hχ⟩
    have hχ' := (M.koszulComplex_d_apply a b (j - 1) j (sub_add_cancel j 1) χ).symm.trans hχ
    refine ⟨(M.hochschildCocycleEquiv a j b).symm ψ,
      ⟨(χ : M.hochschildCochain a (j - 1) b).1, (χ : M.hochschildCochain a (j - 1) b).2, ?_⟩,
      ?_⟩
    · exact congrArg Subtype.val hχ'
    · exact (M.hochschildCocycleEquiv a j b).apply_symm_apply ψ

end BimoduleComplex

/-- The triply graded homology is the homology, in the sense of Mathlib, of the cochain complex
of the Hochschild cohomology groups of the terms. -/
theorem HHH.nonempty_linearEquiv_homology (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] (M.hochschildComplex a j).homology b) := by
  obtain ⟨e⟩ := BimoduleComplex.nonempty_homology_linearEquiv_of_cochainComplex
    (M.hochschildComplex a j) b
  obtain ⟨e'⟩ := BimoduleComplex.nonempty_linearEquiv_of_eq
    (M.hochschildComplex_d a j (b - 1) b (sub_add_cancel b 1))
    (M.hochschildComplex_d a j b (b + 1) rfl)
  exact ⟨(e.trans e').symm⟩

end Soergel
