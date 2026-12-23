import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.PairComplex
import Canon.Lemmas.MainEquivalence.RootRatio.TwistedPair

/-!
# The two-chart complex of a lattice in a twisted bundle

The bundle of a representation is twisted by a line bundle on the curve, which has generators on two
opens and one on a disc.  As for the bundle itself, the multiples by a power of the ideal of the
disc form a subcomplex of the two-chart complex, with classes the sections on the disc modulo the
lattice.

## Main definitions

* `MainEquivalence.RootRatio.DiscTwist`: the generator on the disc.
* `MainEquivalence.RootRatio.twistedInclusion`, `MainEquivalence.RootRatio.twistedClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor LanglandsSpectral
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S : Over (Spec (CommRingCat.of k))}

/-- The part of a disc over an open of the curve. -/
abbrev discOver (c : DiscSquare H (C ⊗ S)) (U : C.left.Opens) : c.D.left.Opens :=
  c.j.left ⁻¹ᵁ (pullback.fst C.hom S.hom ⁻¹ᵁ U)

/-- Restriction of functions on the disc. -/
abbrev resDisc (c : DiscSquare H (C ⊗ S)) {A B : c.D.left.Opens} (h : B ≤ A) :
    Γ(c.D.left, A) →+* Γ(c.D.left, B) :=
  (c.D.left.presheaf.map (homOfLE h).op).hom

/-- A function on the curve as a function on the disc. -/
abbrev curveFunction (c : DiscSquare H (C ⊗ S)) (U : C.left.Opens) :
    Γ(C.left, U) →+* Γ(c.D.left, discOver c U) :=
  ((c.j.left ≫ pullback.fst C.hom S.hom).appLE U (discOver c U) le_rfl).hom

variable {c : DiscSquare H (C ⊗ S)} {U₀ U₁ : C.left.affineOpens}

/-- The part of the disc over a box lies over the open of the curve. -/
theorem discBox_le_discOver (U : C.left.Opens) (W : S.left.Opens) :
    c.j.left ⁻¹ᵁ box C.hom S U W ≤ discOver c U :=
  c.j.left.preimage_mono inf_le_left

/-- The part of the disc over a smaller open is smaller. -/
theorem discOver_mono {U U' : C.left.Opens} (h : U' ≤ U) : discOver c U' ≤ discOver c U :=
  fun _ hx => h hx

/-- A line bundle with generators on two opens of the curve that differ by a function has a
generator on the disc: the units by which the two are its multiples. -/
structure DiscTwist (c : DiscSquare H (C ⊗ S)) (g : Γ(C.left, U₀.1 ⊓ U₁.1)) where
  /-- The multiple on the first open. -/
  unit₀ : Γ(c.D.left, discOver c U₀.1)
  /-- The multiple on the second open. -/
  unit₁ : Γ(c.D.left, discOver c U₁.1)
  isUnit₀ : IsUnit unit₀
  isUnit₁ : IsUnit unit₁
  res_unit₁ : resDisc c (discOver_mono inf_le_right) unit₁ =
    curveFunction c (U₀.1 ⊓ U₁.1) g * resDisc c (discOver_mono inf_le_left) unit₀

section Value

variable (F : c.Side) (V : FDComod.{u, u} k H)

/-- The value on the disc of a section of the twisted bundle on a box. -/
def discValue {U : C.left.Opens} (e : Γ(c.D.left, discOver c U)) (W : S.left.Opens) :
    Γ(bundle F V, box C.hom S U W) →+
      Γ(F.Q.associatedBundle V, c.j.left ⁻¹ᵁ box C.hom S U W) :=
  (DistribSMul.toAddMonoidHom _ (resDisc c (discBox_le_discOver U W) e)).comp
    (comparisonHom F.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U W)))

variable {F V} {U U' : C.left.Opens} {W : S.left.Opens}

theorem discValue_apply (e : Γ(c.D.left, discOver c U)) (s : Γ(bundle F V, box C.hom S U W)) :
    discValue F V e W s = resDisc c (discBox_le_discOver U W) e •
      comparisonHom F.m V (le_refl (c.j.left ⁻¹ᵁ box C.hom S U W)) s :=
  rfl

/-- Values restrict along the curve. -/
theorem res_discValue (h : U' ≤ U) (e : Γ(c.D.left, discOver c U))
    (s : Γ(bundle F V, box C.hom S U W)) :
    (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_mono h le_rfl))
        (discValue F V e W s) =
      discValue F V (resDisc c (discOver_mono h) e) W
        ((bundle F V).res (box_mono h le_rfl) s) := by
  rw [discValue_apply, discValue_apply, Scheme.Modules.res_smul,
    res_comparisonHom F.m V (box_mono h (le_refl W))]
  congr 1
  simp only [resDisc, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The value of a multiple by a function on the curve. -/
theorem discValue_boxFunction (g : Γ(C.left, U)) (e : Γ(c.D.left, discOver c U))
    (s : Γ(bundle F V, box C.hom S U W)) :
    discValue F V e W (boxFunction W C.hom U g • s) =
      discValue F V (curveFunction c U g * e) W s := by
  have key : resDisc c (discBox_le_discOver U W) (curveFunction c U g) =
      c.j.left.appLE (box C.hom S U W) (c.j.left ⁻¹ᵁ box C.hom S U W) le_rfl
        (boxFunction W C.hom U g) := by
    have e := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE c.j.left
      (pullback.fst C.hom S.hom) U (box C.hom S U W) (c.j.left ⁻¹ᵁ box C.hom S U W)
      inf_le_left le_rfl) g
    rw [CommRingCat.comp_apply] at e
    refine Eq.trans ?_ e.symm
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  rw [discValue_apply, discValue_apply, map_mul, key, mul_comm, mul_smul]
  exact congrArg (_ • ·) (comparisonHom_smul F.m V _ _ s)

end Value

section Lattice

variable [IsSeparated C.hom] {F F' : c.Side} {V : FDComod.{u, u} k H} {M M' : ℕ}
  {W : S.left.affineOpens} (hL : F.IsLattice F' V M M')

omit [IsSeparated C.hom] in
/-- A value is in the lattice exactly for the sections of the lattice. -/
theorem discValue_mem_image_iff {U : C.left.affineOpens} {e : Γ(c.D.left, discOver c U.1)}
    (he : IsUnit e) (s' : Γ(bundle F' V, box C.hom S U.1 W.1)) :
    discValue F' V e W.1 s' ∈ F.image F' V M (discOpen c.isDiscAlong (boxOpen U W)) ↔
      s' ∈ LinearMap.range (latticeMap (W := W) hL U) := by
  rw [← comparisonHom_mem_image_iff hL U s', discValue_apply]
  exact Submodule.smul_mem_iff_of_isUnit _ (he.map (resDisc c (discBox_le_discOver U.1 W.1)))

include hL in
omit [IsSeparated C.hom] in
/-- Every section on the disc is, modulo the lattice, a value. -/
theorem exists_discValue_sub_mem [(C ⊗ S).left.IsSeparated] {U : C.left.affineOpens}
    {e : Γ(c.D.left, discOver c U.1)} (he : IsUnit e)
    (n : Γ(F'.Q.associatedBundle V, c.j.left ⁻¹ᵁ box C.hom S U.1 W.1)) :
    ∃ s, discValue F' V e W.1 s - n ∈ F.image F' V M (discOpen c.isDiscAlong (boxOpen U W)) := by
  obtain ⟨e', he'⟩ := (he.map (resDisc c (discBox_le_discOver U.1 W.1))).exists_right_inv
  obtain ⟨s, hs⟩ := exists_sub_mem_discImage c.isDiscAlong hL.contains F'.m (boxOpen U W) (e' • n)
  refine ⟨s, ?_⟩
  have h := Submodule.smul_mem _ (resDisc c (discBox_le_discOver U.1 W.1) e) hs
  rw [smul_sub, smul_smul, he', one_smul] at h
  exact h

variable (F V M W) in
omit [IsSeparated C.hom] in
/-- Multiples of the lattice by functions on the curve. -/
theorem boxScale_mem_latticeBox {U : C.left.affineOpens} (g : Γ(C.left, U.1))
    {s : Γ(bundle F V, box C.hom S U.1 W.1)} (hs : s ∈ latticeBox c F V M W U) :
    boxScale (bundle F V) W.1 U.1 g s ∈ latticeBox c F V M W U :=
  (boxMultiples c F V M W U).smul_mem (boxFunction W.1 C.hom U.1 g) hs

variable (F V M W) in
/-- The complex of the lattice. -/
def twistedLatticeDiff (g : Γ(C.left, U₀.1 ⊓ U₁.1)) :
    latticeBox c F V M W U₀ × latticeBox c F V M W U₁ →ₗ[Γ(S.left, W.1)]
      latticeBox c F V M W (infOpen U₀ U₁) :=
  ((twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g).comp
    ((Submodule.subtype _).prodMap (Submodule.subtype _))).codRestrict _ fun s =>
      sub_mem (boxScale_mem_latticeBox F V M W (U := infOpen U₀ U₁) g
          (resBox_mem_latticeBox (U := U₁) (U' := infOpen U₀ U₁) inf_le_right s.2.2))
        (resBox_mem_latticeBox (U := U₀) (U' := infOpen U₀ U₁) inf_le_left s.1.2)

/-- The differential of the lattice is that of the bundle. -/
theorem coe_twistedLatticeDiff (g : Γ(C.left, U₀.1 ⊓ U₁.1))
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    (twistedLatticeDiff F V M W g s : Γ(bundle F V, box C.hom S (U₀.1 ⊓ U₁.1) W.1)) =
      twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g (s.1, s.2) :=
  rfl

/-- The inclusion commutes with the differentials. -/
theorem latticeMap_twistedLatticeDiff (g : Γ(C.left, U₀.1 ⊓ U₁.1))
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    latticeMap hL (infOpen U₀ U₁) (twistedLatticeDiff F V M W g s) =
      twistedDiff (bundle F' V) W.1 U₀.1 U₁.1 g (latticeMap hL U₀ s.1, latticeMap hL U₁ s.2) := by
  refine latticeMap_eq hL (U := infOpen U₀ U₁) ?_
  have h₁ := Submodule.smul_mem _ (boxFunction W.1 C.hom (U₀.1 ⊓ U₁.1) g)
    (partners_res V (box_mono (inf_le_right : U₀.1 ⊓ U₁.1 ≤ U₁.1) (le_refl W.1))
      (latticeMap_mem hL U₁ s.2))
  have h₀ := partners_res V (box_mono (inf_le_left : U₀.1 ⊓ U₁.1 ≤ U₀.1) (le_refl W.1))
    (latticeMap_mem hL U₀ s.1)
  have h := sub_mem h₁ h₀
  rw [Prod.smul_mk, Prod.mk_sub_mk] at h
  rw [coe_twistedLatticeDiff, twistedDiff_apply, twistedDiff_apply]
  exact h

variable {g : Γ(C.left, U₀.1 ⊓ U₁.1)} (T : DiscTwist c g)

/-- The generator on the overlap. -/
abbrev DiscTwist.unitInf : Γ(c.D.left, discOver c (U₀.1 ⊓ U₁.1)) :=
  resDisc c (discOver_mono inf_le_left) T.unit₀

omit [IsSeparated C.hom] in
theorem DiscTwist.isUnitInf : IsUnit T.unitInf :=
  T.isUnit₀.map (resDisc c (discOver_mono inf_le_left))

omit [IsSeparated C.hom] in
/-- The value of a differential is the difference of the values. -/
theorem discValue_twistedDiff
    (s : Γ(bundle F V, box C.hom S U₀.1 W.1) × Γ(bundle F V, box C.hom S U₁.1 W.1)) :
    discValue F V T.unitInf W.1 (twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g s) =
      (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_mono inf_le_right le_rfl))
          (discValue F V T.unit₁ W.1 s.2) -
        (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_mono inf_le_left le_rfl))
          (discValue F V T.unit₀ W.1 s.1) := by
  rw [twistedDiff_apply, map_sub, discValue_boxFunction, res_discValue inf_le_right,
    res_discValue inf_le_left, T.res_unit₁]

variable [IsAffine S.left] [(C ⊗ S).left.IsSeparated] (hcov : U₀.1 ⊔ U₁.1 = ⊤)

/-- The inclusion of the complex of the lattice in that of the second bundle. -/
def twistedInclusion :
    _root_.DetCohomology.Inclusion (twistedLatticeDiff F V M W g)
      (twistedDiff (bundle F' V) W.1 U₀.1 U₁.1 g) where
  i₀ := (latticeMap hL U₀).prodMap (latticeMap hL U₁)
  i₁ := latticeMap hL (infOpen U₀ U₁)
  comm s := (latticeMap_twistedLatticeDiff hL g s).symm
  injective₀ := (injective_latticeMap hL U₀).prodMap (injective_latticeMap hL U₁)
  injective₁ := injective_latticeMap hL (infOpen U₀ U₁)
  surjective₁ s' := by
    have := F'.Q.isQuasicoherent_associatedBundle V
    obtain ⟨n₀, n₁, hn⟩ := exists_res_sub_res (F'.Q.associatedBundle V) (discBase c W).2
      (discOpen c.isDiscAlong (boxOpen U₀ W)).2 (discOpen c.isDiscAlong (boxOpen U₁ W)).2
      (discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W)).2
      (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1))
      (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1))
      (c.j.left.preimage_mono (preimage_le_box_sup hcov))
      (c.j.left.preimage_mono (box_mono inf_le_left le_rfl))
      (c.j.left.preimage_mono (box_mono inf_le_right le_rfl))
      (fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩) (discValue F' V T.unitInf W.1 s')
    obtain ⟨t₀, ht₀⟩ := exists_discValue_sub_mem hL T.isUnit₀ n₀
    obtain ⟨t₁, ht₁⟩ := exists_discValue_sub_mem hL T.isUnit₁ n₁
    have h := sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W))
      (c.j.left.preimage_mono (box_mono inf_le_right le_rfl)) ht₁)
      (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W))
      (c.j.left.preimage_mono (box_mono inf_le_left le_rfl)) ht₀)
    rw [res_sub, res_sub, sub_sub_sub_comm, hn, ← discValue_twistedDiff T (t₀, t₁), ← map_sub] at h
    have h' := neg_mem h
    rw [← map_neg, neg_sub] at h'
    obtain ⟨m₁, hm₁⟩ :=
      (discValue_mem_image_iff hL (U := infOpen U₀ U₁) T.isUnitInf _).1 h'
    exact ⟨m₁, (t₀, t₁), by
      rw [hm₁]
      exact (sub_add_cancel s' _).symm⟩

end Lattice

end MainEquivalence.RootRatio

end
