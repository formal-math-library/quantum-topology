import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.Translation
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.MainEquivalence.KernelAutomorphisms

/-!
# Contractions of automorphisms of induced bundles

Let `i : M → P` be a homomorphism of groups and `Q` a torsor under `M`.  An automorphism of the
torsor induced from `Q` moves the points that come from `Q`, and it is given by the points of `P`
that move them.  A family of endomorphisms of `P` that fix `M` acts on these points, so it acts on
the automorphisms.  If it contracts the kernel of a homomorphism `r` to the unit, it contracts the
automorphisms that `r` makes trivial to the identity.

## Main result

* `MainEquivalence.exists_contraction_kernelAutomorphisms`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory.BunPicard SatakeTheory.Tori
open scoped MonObj

namespace MainEquivalence

section Torsor

variable {B : Scheme.{u}} {M P N : Over B} [GrpObj M] [GrpObj P] [GrpObj N] {i : M ⟶ P}
  [IsMonHom i] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom] {r : P ⟶ N}
  [IsMonHom r] [IsAffineHom N.hom] [Flat N.hom] [LocallyOfFinitePresentation N.hom] {Y Y' : Over B}
  {Q : SchemeTorsor M Y} {f f' : Y ⟶ Y}

/-- An automorphism of an induced torsor moves the points of the first torsor by `ν`. -/
def IsMovedBy (θ : MapOver f (inducedAlong i Q) (inducedAlong i Q)) (ν : Q.tot ⟶ P) : Prop :=
  toInducedAlong i Q ≫ θ.hom = lift (toInducedAlong i Q) ν ≫ (inducedAlong i Q).act

/-- An automorphism of an induced torsor moves the points of the first one by points of `P`. -/
theorem exists_isMovedBy (hf : f = 𝟙 Y) (θ : MapOver f (inducedAlong i Q) (inducedAlong i Q)) :
    ∃ ν, IsMovedBy θ ν := by
  obtain ⟨ν, hν, -⟩ := (inducedAlong i Q).existsUnique_translation (toInducedAlong i Q)
    (toInducedAlong i Q ≫ θ.hom) (by rw [Category.assoc, θ.isPullback.w, hf, Category.comp_id])
  exact ⟨ν, hν.symm⟩

/-- Points of `P` that `M` conjugates give an automorphism of the induced torsor. -/
theorem exists_mapOver_isMovedBy (hf : f = 𝟙 Y) {ν : Q.tot ⟶ P}
    (hν : (snd Q.tot M ≫ i) * (Q.act ≫ ν) = (fst Q.tot M ≫ ν) * (snd Q.tot M ≫ i)) :
    ∃ θ : MapOver f (inducedAlong i Q) (inducedAlong i Q), IsMovedBy θ ν := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc i (toInducedAlong i Q)
    (toInducedAlong_proj _ Q) (act_toInducedAlong _ Q) (q := f) (F := inducedAlong i Q)
    (lift (toInducedAlong i Q) ν ≫ (inducedAlong i Q).act)
    (by rw [Category.assoc, lift_act_proj, toInducedAlong_proj, hf, Category.comp_id]) (by
      rw [comp_lift_assoc, act_toInducedAlong, ← (inducedAlong i Q).action.act_mul, hν,
        (inducedAlong i Q).action.act_mul, comp_lift_assoc])
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁⟩

namespace IsMovedBy

variable {θ : MapOver f (inducedAlong i Q) (inducedAlong i Q)}
  {θ' : MapOver f' (inducedAlong i Q) (inducedAlong i Q)} {ν ν' : Q.tot ⟶ P}

/-- The points are unique. -/
theorem unique (h : IsMovedBy θ ν) (h' : IsMovedBy θ ν') : ν = ν' :=
  eq_of_lift_act_eq (inducedAlong i Q) (h.symm.trans h')

/-- They determine the automorphism. -/
theorem hom_eq (h : IsMovedBy θ ν) (h' : IsMovedBy θ' ν) (e : f = f') : θ.hom = θ'.hom := by
  subst e
  exact congrArg MapOver.hom (mapOver_ext_of_induced i (h.trans h'.symm))

/-- The points of a composite are the product. -/
theorem comp (h : IsMovedBy θ ν) (h' : IsMovedBy θ' ν') : toInducedAlong i Q ≫ θ'.hom ≫ θ.hom =
    lift (toInducedAlong i Q) (ν * ν') ≫ (inducedAlong i Q).act := by
  rw [reassoc_of% h', θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, h,
    (inducedAlong i Q).action.act_mul]

/-- The smaller group conjugates the points. -/
theorem act_eq (h : IsMovedBy θ ν) :
    (snd Q.tot M ≫ i) * (Q.act ≫ ν) = (fst Q.tot M ≫ ν) * (snd Q.tot M ≫ i) := by
  refine eq_of_lift_act_eq (inducedAlong i Q) (a := fst Q.tot M ≫ toInducedAlong i Q) ?_
  have e := Q.act ≫= h
  rw [reassoc_of% act_toInducedAlong, θ.act_hom, comp_lift_assoc, comp_lift_assoc,
    act_toInducedAlong, lift_fst_assoc, lift_snd, Category.assoc, h] at e
  rw [(inducedAlong i Q).action.act_mul, (inducedAlong i Q).action.act_mul, ← e, comp_lift_assoc]

/-- A homomorphism makes the automorphism trivial if and only if it kills the points. -/
theorem hom_eq_id_iff (h : IsMovedBy θ ν) (hf : f = 𝟙 Y) :
    (inducedMapOver r θ).hom = 𝟙 _ ↔ ν ≫ r = 1 := by
  have e₁ : (toInducedAlong i Q ≫ toInducedAlong r (inducedAlong i Q)) ≫ (inducedMapOver r θ).hom =
      lift (toInducedAlong i Q ≫ toInducedAlong r (inducedAlong i Q)) (ν ≫ r) ≫
        (inducedAlong r (inducedAlong i Q)).act := by
    rw [Category.assoc, toInducedAlong_inducedMapOver, reassoc_of% h, act_toInducedAlong,
      comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  refine ⟨fun e => eq_of_lift_act_eq (inducedAlong r (inducedAlong i Q))
    (a := toInducedAlong i Q ≫ toInducedAlong r (inducedAlong i Q)) ?_, fun e => ?_⟩
  · rw [← e₁, e, Category.comp_id, (inducedAlong r (inducedAlong i Q)).action.act_one_point]
  · have ht := act_toInducedAlong_toInducedAlong i r Q
    refine (existsUnique_induced_desc (i ≫ r)
      (toInducedAlong i Q ≫ toInducedAlong r (inducedAlong i Q)) (by simp) ht (q := f)
      (toInducedAlong i Q ≫ toInducedAlong r (inducedAlong i Q)) (by simp [hf]) ht).unique
        ⟨?_, (inducedMapOver r θ).isPullback.w, (inducedMapOver r θ).act_hom⟩
        ⟨Category.comp_id _, by simp [hf], by simp⟩
    rw [e₁, e, (inducedAlong r (inducedAlong i Q)).action.act_one_point]

/-- Automorphisms correspond along a map of torsors if and only if the points do. -/
theorem comp_eq_iff {Q' : SchemeTorsor M Y'} {q : Y' ⟶ Y} {g : Y' ⟶ Y'} (m : MapOver q Q' Q)
    {ζ : MapOver g (inducedAlong i Q') (inducedAlong i Q')} {ρ : Q'.tot ⟶ P} (h : IsMovedBy θ ν)
    (h' : IsMovedBy ζ ρ) (hf : f = 𝟙 Y) (hg : g = 𝟙 Y') :
    ζ.hom ≫ (inducedMapOver i m).hom = (inducedMapOver i m).hom ≫ θ.hom ↔ ρ = m.hom ≫ ν := by
  have h₁ : toInducedAlong i Q' ≫ ζ.hom ≫ (inducedMapOver i m).hom =
      lift (m.hom ≫ toInducedAlong i Q) ρ ≫ (inducedAlong i Q).act := by
    rw [reassoc_of% h', (inducedMapOver i m).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      toInducedAlong_inducedMapOver]
  have h₂ : toInducedAlong i Q' ≫ (inducedMapOver i m).hom ≫ θ.hom =
      lift (m.hom ≫ toInducedAlong i Q) (m.hom ≫ ν) ≫ (inducedAlong i Q).act := by
    rw [toInducedAlong_inducedMapOver_assoc, h, comp_lift_assoc]
  refine ⟨fun e => eq_of_lift_act_eq (inducedAlong i Q) (h₁.symm.trans ((congrArg _ e).trans h₂)),
    fun e => ?_⟩
  subst hf hg e
  exact congrArg MapOver.hom (compOver_eq_of_induced i (f := q) (m₁ := ζ) (m₂ := inducedMapOver i m)
    (n₁ := inducedMapOver i m) (n₂ := θ) (Category.id_comp q) (Category.comp_id q)
    (h₁.trans h₂.symm))

/-- A family of endomorphisms that fix the smaller group acts on the automorphisms. -/
theorem exists_family (h : IsMovedBy θ ν) (hf' : f' = 𝟙 Y) {S : Over B} {κ : S ⊗ P ⟶ P}
    (hκ : IsHomFamily κ)
    (hi : ∀ {V : Over B} (y : V ⟶ S) (g : V ⟶ M), lift y (g ≫ i) ≫ κ = g ≫ i) (s : Y ⟶ S) :
    ∃ θ' : MapOver f' (inducedAlong i Q) (inducedAlong i Q),
      IsMovedBy θ' (lift (Q.proj ≫ s) ν ≫ κ) := by
  refine exists_mapOver_isMovedBy hf' ?_
  rw [← hi (fst Q.tot M ≫ Q.proj ≫ s), comp_lift_assoc, comp_lift_assoc, reassoc_of% Q.act_proj,
    ← hκ, ← hκ, h.act_eq]

end IsMovedBy

end Torsor

section Bundles

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- A function on an affine scheme gives a map from its product with `X` to the affine line. -/
def toLine {R : CommAlgCat.{u} k} (t : R) : X ⊗ (algSpec (.of k)).obj (op R) ⟶
    (algSpec (.of k)).obj (op (.of k (Polynomial k))) :=
  snd _ _ ≫ (algSpec (.of k)).map (CommAlgCat.ofHom (Polynomial.aeval t)).op

/-- These maps are compatible with maps of algebras. -/
theorem whiskerLeft_toLine {R S : CommAlgCat.{u} k} (f : R ⟶ S) (t : R) :
    X ◁ (algSpec (.of k)).map f.op ≫ toLine X t = toLine X (f.hom t) := by
  have h : (Polynomial.aeval (f.hom t) : Polynomial k →ₐ[k] S) =
      f.hom.comp (Polynomial.aeval t) := by
    ext; simp
  rw [toLine, toLine, h, whiskerLeft_snd_assoc, ← Functor.map_comp]
  rfl

/-- A constant function gives a map that factors through a point of the affine line. -/
theorem exists_toLine_eq {R : CommAlgCat.{u} k} (x : k) :
    ∃ y, toLine X (algebraMap k R x) =
      y ≫ (algSpec (.of k)).map (CommAlgCat.ofHom (Polynomial.aeval x)).op := by
  have h : (Polynomial.aeval (algebraMap k R x) : Polynomial k →ₐ[k] R) =
      (Algebra.ofId k R).comp (Polynomial.aeval x) := by
    ext; simp
  refine ⟨snd _ _ ≫ (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.ofId k R)).op, ?_⟩
  rw [toLine, h, Category.assoc, ← Functor.map_comp]
  rfl

variable {X} {M P N : Over (Spec (CommRingCat.of k))} [GrpObj M] [GrpObj P] [GrpObj N]
  [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom] [IsAffineHom N.hom]
  [Flat N.hom] [LocallyOfFinitePresentation N.hom] {i : M ⟶ P} [IsMonHom i] {r : P ⟶ N}
  [IsMonHom r] {V : ClassicalPrestack k}
  {z : V.toBasedCategory ⥤ᵇ (bunStack X M).toBasedCategory} {a b : V.obj}

/-- The map of torsors of an automorphism of an induced bundle. -/
def kernelTorsorMap (n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b) :
    MapOver (X ◁ (algSpec (.of k)).map (BunPoint.Hom.map n.hom).op)
      (inducedAlong i (BunPoint.torsor (z.obj b))) (inducedAlong i (BunPoint.torsor (z.obj b))) :=
  BunPoint.Hom.torsor n.hom

/-- It lies over the identity. -/
theorem whiskerLeft_map_hom
    (n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b) :
    X ◁ (algSpec (.of k)).map (BunPoint.Hom.map n.hom).op = 𝟙 _ := by
  have h : BunPoint.Hom.map n.hom = 𝟙 _ := n.map_eq_id
  rw [h]
  simp

/-- Automorphisms that move the points of a bundle in the same way agree. -/
theorem eq_of_isMovedBy {m n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b}
    {ν : (BunPoint.torsor (z.obj b)).tot ⟶ P} (hm : IsMovedBy (kernelTorsorMap m) ν)
    (hn : IsMovedBy (kernelTorsorMap n) ν) : m = n :=
  KernelAutomorphism.ext (BunPoint.Hom.ext (m.map_eq_id.trans n.map_eq_id.symm)
    (hm.hom_eq hn ((whiskerLeft_map_hom m).trans (whiskerLeft_map_hom n).symm)))

/-- The points of a product of automorphisms. -/
theorem IsMovedBy.mul {m n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b}
    {ν ν' : (BunPoint.torsor (z.obj b)).tot ⟶ P} (hm : IsMovedBy (kernelTorsorMap m) ν)
    (hn : IsMovedBy (kernelTorsorMap n) ν') : IsMovedBy (kernelTorsorMap (m * n)) (ν' * ν) :=
  hn.comp hm

/-- The points of an automorphism along a map of bundles. -/
theorem IsMovedBy.map_kernel
    {n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) a}
    {ν : (BunPoint.torsor (z.obj a)).tot ⟶ P} (h : IsMovedBy (kernelTorsorMap n) ν) (f : a ⟶ b) :
    IsMovedBy (kernelTorsorMap ((kernelAutomorphisms (z.comp (bunStackMap X i))
      (bunStackMap X r)).map f n)) ((BunPoint.Hom.torsor (z.map f)).hom ≫ ν) := by
  obtain ⟨ρ, hρ⟩ := exists_isMovedBy (whiskerLeft_map_hom _)
    (kernelTorsorMap ((kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r)).map f n))
  have e := (h.comp_eq_iff (BunPoint.Hom.torsor (z.map f)) hρ (whiskerLeft_map_hom n)
    (whiskerLeft_map_hom _)).1 (congrArg (fun m => m.torsor.hom)
      (map_comp_kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r) f n))
  rwa [← e]

variable {κ : (algSpec (.of k)).obj (op (.of k (Polynomial k))) ⊗ P ⟶ P} (hκ : IsHomFamily κ)
  (hi : ∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ _) (g : V ⟶ M),
    lift y (g ≫ i) ≫ κ = g ≫ i)
  (hr : ∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ _) (g : V ⟶ P), g ≫ r = 1 →
    lift y g ≫ κ ≫ r = 1)

include hκ hi hr

/-- A member of a family of endomorphisms acts on an automorphism of an induced bundle. -/
theorem exists_isMovedBy_family
    (n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b)
    (t : BunPoint.algebra (z.obj b)) :
    ∃ (n' : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b)
      (ν : (BunPoint.torsor (z.obj b)).tot ⟶ P), ν ≫ r = 1 ∧ IsMovedBy (kernelTorsorMap n) ν ∧
      IsMovedBy (kernelTorsorMap n')
        (lift ((BunPoint.torsor (z.obj b)).proj ≫ toLine X t) ν ≫ κ) := by
  obtain ⟨ν, hν⟩ := exists_isMovedBy (whiskerLeft_map_hom n) (kernelTorsorMap n)
  have hνr : ν ≫ r = 1 := (hν.hom_eq_id_iff (whiskerLeft_map_hom n)).1
    (congrArg (fun m => m.torsor.hom) n.map_hom)
  have hid : X ◁ (algSpec (.of k)).map (𝟙 (BunPoint.algebra (z.obj b))).op = 𝟙 _ := by simp
  obtain ⟨θ, hθ⟩ := hν.exists_family hid hκ hi (toLine X t)
  exact ⟨⟨⟨𝟙 _, θ⟩, BunPoint.Hom.ext rfl ((hθ.hom_eq_id_iff hid).2
    (by rw [Category.assoc, hr _ _ hνr]))⟩, ν, hνr, hν, hθ⟩

/-- **A contraction of a group to a subgroup contracts automorphisms of induced bundles.**  The
affine line acts on the group `P` by endomorphisms that fix the subgroup `M`, and it contracts the
kernel of the homomorphism `r`.  So it contracts the automorphisms of bundles induced from `M` that
`r` makes trivial. -/
theorem exists_contraction_kernelAutomorphisms
    (h₀ : ∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (algSpec _).obj (op (.of k k)))
      (g : V ⟶ P), g ≫ r = 1 →
        lift (y ≫ (algSpec _).map (CommAlgCat.ofHom (Polynomial.aeval 0)).op) g ≫ κ = 1)
    (h₁ : ∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (algSpec _).obj (op (.of k k)))
      (g : V ⟶ P), lift (y ≫ (algSpec _).map (CommAlgCat.ofHom (Polynomial.aeval 1)).op) g ≫ κ = g)
    (z : V.toBasedCategory ⥤ᵇ (bunStack X M).toBasedCategory) :
    ∃ c : ∀ b : V.obj, V.p.obj b →
        (kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r)).obj b →*
          (kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r)).obj b,
      (∀ {a b : V.obj} (f : a ⟶ b) (t : V.p.obj a)
        (n : (kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r)).obj a),
        (kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r)).map f (c a t n) =
          c b ((V.p.map f).hom t)
            ((kernelAutomorphisms (z.comp (bunStackMap X i)) (bunStackMap X r)).map f n)) ∧
      (∀ b n, c b 0 n = 1) ∧ ∀ b n, c b 1 n = n := by
  let s (b : V.obj) (t : V.p.obj b) : BunPoint.algebra (z.obj b) :=
    (eqToHom (z.w_obj b).symm).hom t
  choose c ν hνr hν hc using fun (b : V.obj) (t : V.p.obj b)
    (n : KernelAutomorphism (z.comp (bunStackMap X i)) (bunStackMap X r) b) =>
    exists_isMovedBy_family hκ hi hr n (s b t)
  have hs {a b : V.obj} (f : a ⟶ b) (t : V.p.obj a) :
      (BunPoint.Hom.map (z.map f)).hom (s a t) = s b ((V.p.map f).hom t) := by
    have h : eqToHom (z.w_obj a).symm ≫ BunPoint.Hom.map (z.map f) =
        V.p.map f ≫ eqToHom (z.w_obj b).symm := by
      rw [show BunPoint.Hom.map (z.map f) = eqToHom _ ≫ V.p.map f ≫ eqToHom _ from
        Functor.congr_hom z.w f]
      exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
    exact congrArg (fun m => m.hom t) h
  refine ⟨fun b t => MonoidHom.mk' (c b t) fun m n => eq_of_isMovedBy (hc b t (m * n)) ?_,
    fun {a b} f t n => eq_of_isMovedBy ((hc a t n).map_kernel f) ?_,
    fun b n => eq_of_isMovedBy (hc b 0 n) ?_, fun b n => eq_of_isMovedBy (hc b 1 n) ?_⟩
  · rw [(hν b t (m * n)).unique ((hν b t m).mul (hν b t n)), hκ]
    exact (hc b t m).mul (hc b t n)
  · have h := hc b ((V.p.map f).hom t) ((kernelAutomorphisms _ _).map f n)
    rw [(hν b ((V.p.map f).hom t) _).unique ((hν a t n).map_kernel f), ← hs,
      ← whiskerLeft_toLine] at h
    rw [comp_lift_assoc, reassoc_of% (BunPoint.Hom.torsor (z.map f)).isPullback.w]
    exact h
  · obtain ⟨y, hy⟩ := exists_toLine_eq X (R := BunPoint.algebra (z.obj b)) (0 : k)
    have h : s b 0 = algebraMap k _ 0 := (map_zero _).trans (map_zero _).symm
    rw [h, hy, ← Category.assoc, h₀ _ _ (hνr b 0 n)]
    exact (Category.comp_id _).trans (GrpObj.RightAction.act_one_point _ _).symm
  · obtain ⟨y, hy⟩ := exists_toLine_eq X (R := BunPoint.algebra (z.obj b)) (1 : k)
    have h : s b 1 = algebraMap k _ 1 := (map_one _).trans (map_one _).symm
    rw [h, hy, ← Category.assoc, h₁]
    exact hν b 1 n

end Bundles

end MainEquivalence

end
