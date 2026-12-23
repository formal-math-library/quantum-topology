import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.SquareMap
import Canon.Lemmas.MainEquivalence.RootRatio.TwistedClasses

/-!
# Maps of lattices in twisted bundles

Maps of discs and of the bundles on them over a map of bases take the two-chart complex of a
lattice in a twisted bundle to that of the images, and classes to classes, when the generators of
the twist on the discs correspond.

## Main definitions

* `MainEquivalence.RootRatio.DiscTwist.IsPulledBack`: the generators correspond.

## Main results

* `MainEquivalence.RootRatio.twistedLatticeDiff_latticePairHom`
* `MainEquivalence.RootRatio.twistedClass_boxHom`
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
  {C S S' : Over (Spec (CommRingCat.of k))} {σ : S' ⟶ S} {c : DiscSquare H (C ⊗ S)}
  {c' : DiscSquare H (C ⊗ S')}

/-- The part of the second disc over an open of the curve goes to that of the first. -/
theorem discOver_le (h : DiscSquare.Hom σ c c') (U : C.left.Opens) :
    discOver c' U ≤ h.π.left ⁻¹ᵁ discOver c U := by
  intro x hx
  show (pullback.fst C.hom S.hom) (c.j.left (h.π.left x)) ∈ U
  have e : c.j.left (h.π.left x) = (C ◁ σ).left (c'.j.left x) :=
    congrArg (fun t : c'.D ⟶ C ⊗ S => t.left x) h.comm
  rw [e, Bun.whiskerLeft_left_eq_totalMap]
  show (totalMap C.hom σ ≫ pullback.fst C.hom S.hom) (c'.j.left x) ∈ U
  rw [totalMap, pullback.lift_fst]
  exact hx

/-- Inverse images of functions on the disc over an open of the curve. -/
abbrev discPull (h : DiscSquare.Hom σ c c') (U : C.left.Opens) :
    Γ(c.D.left, discOver c U) →+* Γ(c'.D.left, discOver c' U) :=
  (h.π.left.appLE (discOver c U) (discOver c' U) (discOver_le h U)).hom

variable {U₀ U₁ : C.left.affineOpens} {g : Γ(C.left, U₀.1 ⊓ U₁.1)}

/-- The generator on the second disc is the inverse image of that on the first. -/
structure DiscTwist.IsPulledBack (h : DiscSquare.Hom σ c c') (T : DiscTwist c g)
    (T' : DiscTwist c' g) : Prop where
  unit₀ : discPull h U₀.1 T.unit₀ = T'.unit₀
  unit₁ : discPull h U₁.1 T.unit₁ = T'.unit₁

variable {h : DiscSquare.Hom σ c c'} {F G : c.Side} {F' G' : c'.Side}
  (gF : DiscSquare.Side.Hom h F F') (gG : DiscSquare.Side.Hom h G G') (V : FDComod.{u, u} k H)
  {W : S.left.affineOpens} {W' : S'.left.affineOpens} (hW : W'.1 ≤ σ.left ⁻¹ᵁ W.1)

/-- Maps of sections on boxes commute with functions on the curve. -/
theorem boxHom_boxFunction {U : C.left.Opens} (a : Γ(C.left, U))
    (s : Γ(bundle F V, box C.hom S U W.1)) :
    boxHom gF V hW U (boxFunction W.1 C.hom U a • s) =
      boxFunction W'.1 C.hom U a • boxHom gF V hW U s := by
  refine (comparisonHom_smul gF.p V (box_le_preimage_whisker σ U hW) _ s).trans ?_
  refine congrArg (· • _) ?_
  have e : (C ◁ σ).left ≫ pullback.fst C.hom S.hom = pullback.fst C.hom S'.hom := by
    rw [Bun.whiskerLeft_left_eq_totalMap]
    exact pullback.lift_fst _ _ _
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (C ◁ σ).left
    (pullback.fst C.hom S.hom) U (box C.hom S U W.1) (box C.hom S' U W'.1) inf_le_left
    (box_le_preimage_whisker σ U hW)) a).trans ?_
  simp only [e]
  rfl

/-- The differentials of the twisted bundles commute with the maps. -/
theorem twistedDiff_boxHom
    (s : Γ(bundle F V, box C.hom S U₀.1 W.1) × Γ(bundle F V, box C.hom S U₁.1 W.1)) :
    twistedDiff (bundle F' V) W'.1 U₀.1 U₁.1 g
        (boxHom gF V hW U₀.1 s.1, boxHom gF V hW U₁.1 s.2) =
      boxHom gF V hW (U₀.1 ⊓ U₁.1) (twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g s) := by
  rw [twistedDiff_apply, twistedDiff_apply, map_sub, boxHom_boxFunction,
    boxHom_res gF V hW inf_le_right, boxHom_res gF V hW inf_le_left]

/-- The map of discs takes values to values. -/
theorem comparisonHom_discValue (U : C.left.affineOpens) (e : Γ(c.D.left, discOver c U.1))
    (s : Γ(bundle F V, box C.hom S U.1 W.1)) :
    comparisonHom gF.q V (discBox_le h hW U) (discValue F V e W.1 s) =
      discValue F' V (discPull h U.1 e) W'.1 (boxHom gF V hW U.1 s) := by
  rw [discValue_apply, discValue_apply, ← discHom_comparisonHom gF V hW U s]
  refine (comparisonHom_smul gF.q V (discBox_le h hW U) _ _).trans ?_
  refine congrArg (· • _) ?_
  simp only [resDisc, discPull, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

variable {M N M' N' : ℕ} [IsSeparated C.hom]

/-- The differentials of the lattices commute with the maps. -/
theorem twistedLatticeDiff_latticePairHom (hM : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N)
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    twistedLatticeDiff F' V N W' g (latticePairHom gF V hW U₀ U₁ hM s) =
      latticeHom gF V hW hM (infOpen U₀ U₁) (twistedLatticeDiff F V M W g s) :=
  Subtype.ext (twistedDiff_boxHom gF V hW (s.1.1, s.2.1))

variable [(C ⊗ S).left.IsSeparated] [(C ⊗ S').left.IsSeparated] [IsAffine S.left]
  [IsAffine S'.left] {hL : F.IsLattice G V M M'} {hL' : F'.IsLattice G' V N N'}
  (hg : IsLatticeHom gF gG V hL hL') (hcov : U₀.1 ⊔ U₁.1 = ⊤) {T : DiscTwist c g}
  {T' : DiscTwist c' g} (hT : T.IsPulledBack h T')

include hg in
/-- The inclusions commute with the maps, in degree `0`. -/
theorem twistedInclusion₀_boxHom
    (s : latticeBox c F V M W U₀ × latticeBox c F V M W U₁) :
    (twistedInclusion (W := W') hL' T' hcov).i₀ (latticePairHom gF V hW U₀ U₁ hg.le s) =
      chartPairHom gG V hW U₀ U₁ ((twistedInclusion (W := W) hL T hcov).i₀ s) :=
  Prod.ext (hg.map_partner W W' hW U₀ s.1).symm (hg.map_partner W W' hW U₁ s.2).symm

include hg in
/-- The inclusions commute with the maps, in degree `1`. -/
theorem twistedInclusion₁_boxHom (s : latticeBox c F V M W (infOpen U₀ U₁)) :
    (twistedInclusion (W := W') hL' T' hcov).i₁ (latticeHom gF V hW hg.le (infOpen U₀ U₁) s) =
      boxHom gG V hW (U₀.1 ⊓ U₁.1) ((twistedInclusion (W := W) hL T hcov).i₁ s) :=
  (hg.map_partner W W' hW (infOpen U₀ U₁) s).symm

include hT in
/-- **The map of classes is compatible with the classes of pairs.** -/
theorem twistedClass_boxHom
    (p : Submodule.comap (twistedDiff (bundle G V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) hL T hcov).i₁))
    (h' : chartPairHom gG V hW U₀ U₁ p.1 ∈
      Submodule.comap (twistedDiff (bundle G' V) W'.1 U₀.1 U₁.1 g)
        (LinearMap.range (twistedInclusion (W := W') hL' T' hcov).i₁)) :
    (twistedClasses T' hcov hL').cls ⟨_, h'⟩ =
      classMap gF gG V hW hg hcov ((twistedClasses T hcov hL).cls p) := by
  obtain ⟨n, hn⟩ := exists_isTwistedClass T hcov hL p
  show twistedClass T' hcov hL' ⟨_, h'⟩ = classMap gF gG V hW hg hcov (twistedClass T hcov hL p)
  rw [twistedClass_eq T hcov hL p hn, classMap_classMk]
  refine twistedClass_eq T' hcov hL' ⟨_, h'⟩ ⟨?_, ?_⟩
  · have := discHom_mem_image gF gG V hW hg U₀ hn.1
    rw [map_sub, comparisonHom_res, comparisonHom_discValue gG V hW, hT.unit₀] at this
    rw [res_comparisonHom_le]
    exact this
  · have := discHom_mem_image gF gG V hW hg U₁ hn.2
    rw [map_sub, comparisonHom_res, comparisonHom_discValue gG V hW, hT.unit₁] at this
    rw [res_comparisonHom_le]
    exact this

end MainEquivalence.RootRatio

end
