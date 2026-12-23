import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Constant
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DegreeZeroPicard
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Group

/-!
# The Jacobian is its own dual

Let `β` be a biadditive class on `J × J` which along the curve `f : X ⟶ J` is the universal
class `u`. It is the class of a rigidified bundle `Q` with fibres in `Pic⁰`. A family `L` on
`J × T` with fibres in `Pic⁰` has inverse image `u(a)` along the curve for one morphism
`a : T ⟶ J`. The quotient `L / Q(a)` has translates by points of the curve equal to itself at
every field-valued point, hence, `J` being proper, everywhere, and so is trivial: `(J, Q)` is the
dual of `J`.

## Main results

* `AlgebraicGeometry.Autoduality.eq_one_of_additive`: an additive class trivial along the curve
  is trivial.
* `AlgebraicGeometry.Autoduality.exists_isDualAbelianVariety`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Scheme.LineClass _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [IsAlgClosed k] {X J : Over (Spec (CommRingCat.of k))} [GrpObj J]
  [IsProper J.hom] [AlgebraicGeometry.IsIntegral J.left] {f : X ⟶ J} {x : 𝟙_ _ ⟶ X}
  {U : RigidifiedLineBundle x J}
  {u : (X ⊗ J).left.LineClass} (hu : LineClass.mk U.bundle.1 U.bundle.2 = u)

variable
  (hexists : ∀ (S : Over (Spec (CommRingCat.of k))) (L : (X ⊗ S).left.Modules)
    (hL : L.IsInvertible), along (sectionAlong x S) (LineClass.mk L hL) = 1 →
      HasFibreDegree L 0 → ∃ a : S ⟶ J, along (X ◁ a) u = LineClass.mk L hL)
  (hinj : ∀ S : Over (Spec (CommRingCat.of k)),
    Function.Injective fun a : S ⟶ J ↦ along (X ◁ a) u)
  (hdeg₀ : HasFibreDegree U.bundle.1 0) (hone : along (X ◁ η[J]) u = 1)
  (hcrit : ∀ (T : Over (Spec (CommRingCat.of k))) (L : (J ⊗ T).left.LineClass),
    along (lift (toUnit T ≫ η[J]) (𝟙 T)) L = 1 →
      along (lift ((fst X (J ⊗ T) ≫ f) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)) L =
        along (snd X (J ⊗ T)) L → L = 1)
  (hfx : x ≫ f = η[J])

omit [IsAlgClosed k] [GrpObj J] [IsProper J.hom] [AlgebraicGeometry.IsIntegral J.left] in
/-- The value of the universal class at a constant point. -/
theorem along_whiskerLeft_toUnit {S : Over (Spec (CommRingCat.of k))} (b : 𝟙_ _ ⟶ J) :
    along (X ◁ (toUnit S ≫ b)) u = along (X ◁ toUnit S) (along (X ◁ b) u) := by
  rw [along_along, ← MonoidalCategory.whiskerLeft_comp]

omit [IsAlgClosed k] [IsProper J.hom] [AlgebraicGeometry.IsIntegral J.left] in
include hu hdeg₀ hone in
/-- A bundle trivial at every field-valued point has fibres of degree zero. -/
theorem hasFibreDegree_zero_of_forall_point {S : Over (Spec (CommRingCat.of k))}
    {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible)
    (h : ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (s : Over.mk b ⟶ S), along (X ◁ s) (LineClass.mk L hL) = 1) :
    HasFibreDegree L 0 := fun K _ b s ↦ by
  have h₁ : along (X ◁ (toUnit (Over.mk b) ≫ η[J])) u = 1 := by
    rw [along_whiskerLeft_toUnit, hone, along_one]
  rw [← hu] at h₁
  obtain ⟨e⟩ := mk_eq_mk_iff.1 (h₁.trans (h K b s).symm)
  refine Scheme.Modules.HasLineDegree.of_iso ?_ e
  have := hdeg₀.pullback (toUnit (Over.mk b) ≫ η[J]) K b (𝟙 _)
  exact this.of_iso ((Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr (by rw [← Over.comp_left, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])).app _)

include hu hexists hinj hdeg₀ hone hcrit hfx in
/-- A class on `J × T` trivial at the origin and along the curve, and additive at every
field-valued point of `T`, is trivial. -/
theorem eq_one_of_additive {T : Over (Spec (CommRingCat.of k))} (d : (J ⊗ T).left.LineClass)
    (hd : along (lift (toUnit T ≫ η[J]) (𝟙 T)) d = 1) (hf : along (f ▷ T) d = 1)
    (hadd : ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (t : Over.mk b ⟶ T) {S : Over (Spec (CommRingCat.of k))} (a a' : S ⟶ J)
      (r : S ⟶ Over.mk b), along (lift (a * a') (r ≫ t)) d =
        along (lift a (r ≫ t)) d * along (lift a' (r ≫ t)) d) :
    d = 1 := by
  refine hcrit T d hd (div_eq_one.1 ?_)
  set τ : X ⊗ (J ⊗ T) ⟶ J ⊗ T :=
    lift ((fst X (J ⊗ T) ≫ f) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) with hτ
  set E := along τ d / along (snd X (J ⊗ T)) d with hE
  -- at a field-valued point the class is trivial
  have hpt : ∀ (K : Type u) [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
      (s : Over.mk b ⟶ J ⊗ T), along (X ◁ s) E = 1 := fun K _ b s ↦ by
    have h₁ : (X ◁ s) ≫ τ = lift ((fst X (Over.mk b) ≫ f) * (snd _ _ ≫ s ≫ fst _ _))
        (snd _ _ ≫ s ≫ snd _ _) := by
      rw [hτ, comp_lift, comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc,
        whiskerLeft_snd_assoc]
    have h₂ : (X ◁ s) ≫ snd X (J ⊗ T) =
        lift (snd _ _ ≫ s ≫ fst _ _) (snd X (Over.mk b) ≫ s ≫ snd _ _) := by
      rw [whiskerLeft_snd]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h₃ : lift (fst X (Over.mk b) ≫ f) (snd _ _ ≫ s ≫ snd _ _) =
        (X ◁ (s ≫ snd _ _)) ≫ (f ▷ T) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hE, along_div, along_along, along_along, h₁, h₂, hadd K b (s ≫ snd _ _) _ _ (snd _ _),
      h₃, ← along_along, hf, along_one, _root_.one_mul, div_self']
  -- the class is induced by a morphism to `J`
  obtain ⟨M, hM, hME⟩ := mk_surjective E
  have hσ : ∀ {S : Over (Spec (CommRingCat.of k))} (σ : S ⟶ X ⊗ (J ⊗ T)),
      σ ≫ fst _ _ ≫ f = 1 → along σ E = 1 := fun σ h ↦ by
    rw [hE, along_div, along_along, along_along, hτ, comp_lift, comp_mul, h, _root_.one_mul,
      show lift (σ ≫ snd _ _ ≫ fst _ _) (σ ≫ snd _ _ ≫ snd _ _) = σ ≫ snd X (J ⊗ T) by
        apply CartesianMonoidalCategory.hom_ext <;> simp, div_self']
  have hx : along (sectionAlong x (J ⊗ T)) E = 1 := hσ _ (by
    rw [sectionAlong, lift_fst_assoc, Category.assoc, hfx, Hom.one_def])
  obtain ⟨e, he⟩ := hexists _ M hM (hME ▸ hx)
    (hasFibreDegree_zero_of_forall_point hu hdeg₀ hone hM fun K _ b s ↦ hME ▸ hpt K b s)
  rw [hME] at he
  suffices h : e = 1 by
    rw [← he, h, Hom.one_def, along_whiskerLeft_toUnit, hone, along_one]
  -- it sends every point to the origin, so it is constant along `J`
  have hone' : ∀ S : Over (Spec (CommRingCat.of k)), along (X ◁ (1 : S ⟶ J)) u = 1 := fun S ↦ by
    rw [Hom.one_def, along_whiskerLeft_toUnit, hone, along_one]
  have hcomp : ∀ {S : Over (Spec (CommRingCat.of k))} (s : S ⟶ J ⊗ T),
      along (X ◁ s) E = 1 → s ≫ e = 1 := fun {S} s h ↦ hinj S <| by
    dsimp only
    rw [hone', MonoidalCategory.whiskerLeft_comp, ← along_along, he, h]
  obtain ⟨V, hV, hVmem, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := J.left) (x := η[J].left (IsLocalRing.closedPoint k)) (U := ⊤) trivial
  have hmem : ∀ p, e.left p ∈ V := fun p ↦ by
    let b := (J ⊗ T).left.fromSpecResidueField p ≫ (J ⊗ T).hom
    let s : Over.mk b ⟶ J ⊗ T := Over.homMk ((J ⊗ T).left.fromSpecResidueField p) rfl
    have hs := congrArg (fun g : Over.mk b ⟶ J ↦ g.left (IsLocalRing.closedPoint _))
      (hcomp s (hpt _ b s))
    simp only [Hom.one_def, Over.comp_left, Scheme.Hom.comp_apply] at hs
    rw [show s.left (IsLocalRing.closedPoint _) = p from
      Scheme.fromSpecResidueField_apply p _] at hs
    rw [hs, Subsingleton.elim (α := PrimeSpectrum k)
      ((toUnit (Over.mk b)).left _) (IsLocalRing.closedPoint k)]
    exact hVmem
  let σ : T ⟶ J ⊗ T := lift (toUnit T ≫ η[J]) (𝟙 T)
  have hconst : e = snd J T ≫ σ ≫ e := Over.OverMorphism.ext <| by
    simp only [Over.comp_left]
    exact eq_snd_comp_of_forall_apply_mem (IsPullback.of_hasPullback J.hom T.hom) σ.left
      (congrArg CommaMorphism.left (lift_snd (toUnit T ≫ η[J]) (𝟙 T))) e.left hV hmem
  have h₀ : along (X ◁ σ) E = 1 := by
    have h₁ : (X ◁ σ) ≫ τ = f ▷ T := by
      rw [hτ, comp_lift, comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc,
        whiskerLeft_snd_assoc, lift_fst, lift_snd, Category.comp_id, ← Category.assoc,
        comp_toUnit, ← Hom.one_def, _root_.mul_one]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hE, along_div, along_along, along_along, h₁, hf, whiskerLeft_snd, ← along_along, hd,
      along_one, div_one]
  rw [hconst, hcomp σ h₀, comp_one]

omit [IsAlgClosed k] [IsProper J.hom] [AlgebraicGeometry.IsIntegral J.left] in
/-- Inverse image of the class of a rigidified bundle. -/
theorem mk_pullback {S T : Over (Spec (CommRingCat.of k))} (Q : RigidifiedLineBundle η[J] S)
    (a : T ⟶ S) :
    LineClass.mk (Q.pullback a).bundle.1 (Q.pullback a).bundle.2 =
      along (J ◁ a) (LineClass.mk Q.bundle.1 Q.bundle.2) :=
  rfl

/-- Rigidified bundles over `J` with one class are isomorphic. -/
theorem isomorphic_of_mk_eq {T : Over (Spec (CommRingCat.of k))}
    {L L' : RigidifiedLineBundle η[J] T}
    (h : LineClass.mk L.bundle.1 L.bundle.2 = LineClass.mk L'.bundle.1 L'.bundle.2) :
    L.Isomorphic L' := by
  obtain ⟨e⟩ := mk_eq_mk_iff.1 h
  have hS : ∀ (S : Over (Spec (CommRingCat.of k))) (V : S.left.Opens),
      Function.Surjective ((snd J S).left.app V) := fun S V ↦ by
    have : CompactSpace J.left := QuasiCompact.compactSpace_of_compactSpace J.hom
    have : QuasiSeparatedSpace J.left := quasiSeparatedSpace_of_quasiSeparated J.hom
    exact surjective_app_snd (IsPullback.of_hasPullback J.hom S.hom)
      (bijective_appTop_of_universallyClosed J.hom) (lift (toUnit S ≫ η[J]) (𝟙 S)).left
      (congrArg CommaMorphism.left (lift_snd (toUnit S ≫ η[J]) (𝟙 S))) V
  exact Quotient.exact (s := RigidifiedLineBundle.setoid η[J] T)
    ((classOf_bundle _ hS L).symm.trans ((classOf_eq_of_iso _ hS e).trans (classOf_bundle _ hS L')))

variable [IsAbelianVariety J] {β : (J ⊗ J).left.LineClass}
  (hleft : ∀ {S : Over (Spec (CommRingCat.of k))} (a a' b : S ⟶ J),
    along (lift (a * a') b) β = along (lift a b) β * along (lift a' b) β)
  (hright : ∀ {S : Over (Spec (CommRingCat.of k))} (a b b' : S ⟶ J),
    along (lift a (b * b')) β = along (lift a b) β * along (lift a b') β)
  (hcurve : ∀ {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) (c : S ⟶ J),
    along (lift (y ≫ f) c) β = along (lift y c) u)
  (hdeg : ∀ {S : Over (Spec (CommRingCat.of k))} {L : (J ⊗ S).left.Modules},
    L.IsInvertible → HasPicZeroFibres L →
      HasFibreDegree ((Scheme.Modules.pullback (f ▷ S).left).obj L) 0)

omit [IsProper J.hom] in
include hu hexists hinj hdeg₀ hone hcrit hfx hleft hright hcurve hdeg in
/-- **Autoduality of the Jacobian**: a biadditive class which along the curve is the universal
class gives `J` the structure of its own dual abelian variety, the inverse image along the curve
being the identity. -/
theorem exists_isDualAbelianVariety : ∃ Q : RigidifiedLineBundle η[J] J,
    IsDualAbelianVariety J J Q ∧ Q.IsTensorLaw ∧
      ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ J),
        Nonempty ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1 ≅
          (Scheme.Modules.pullback (f ▷ S).left).obj
            ((Scheme.Modules.pullback (J ◁ a).left).obj Q.bundle.1)) := by
  obtain ⟨N, hN, hNβ⟩ := mk_surjective β
  have hrig : along (sectionAlong η[J] J) β = 1 := by
    have := hleft (1 : J ⟶ J) 1 (𝟙 J)
    rw [_root_.one_mul, left_eq_mul] at this
    rw [sectionAlong, ← Hom.one_def]
    exact this
  rw [← hNβ] at hrig
  obtain ⟨ρ⟩ := mk_eq_one_iff.1 hrig
  let Q : RigidifiedLineBundle η[J] J := ⟨⟨N, hN⟩, ρ⟩
  have hQ : LineClass.mk Q.bundle.1 Q.bundle.2 = β := hNβ
  -- the fibres are additive and induce the universal class along the curve
  have hval : ∀ {S T : Over (Spec (CommRingCat.of k))} (g : S ⟶ J) (t : S ⟶ T) (a : T ⟶ J),
      along (lift g t) (along (J ◁ a) β) = along (lift g (t ≫ a)) β := fun g t a ↦ by
    rw [along_along, lift_whiskerLeft]
  have hres : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J),
      along (f ▷ S) (along (J ◁ a) β) = along (X ◁ a) u := fun {S} a ↦ by
    have : (f ▷ S) ≫ (J ◁ a) = lift (fst X S ≫ f) (snd X S ≫ a) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [along_along, this, hcurve]
    congr 1
  have hzero : HasPicZeroFibres Q.bundle.1 := fun K _ b s ↦ by
    refine ⟨Q.bundle.2.pullback _, (mk_eq_mk_iff (hL := (Q.bundle.2.pullback _).pullback _)
      (hM := ((Q.bundle.2.pullback _).pullback _).tensorObj
        ((Q.bundle.2.pullback _).pullback _))).1 ?_⟩
    change along (μ[J] ▷ Over.mk b) (along (J ◁ s) (LineClass.mk Q.bundle.1 Q.bundle.2)) =
      along (fst J J ▷ _) (along (J ◁ s) (LineClass.mk Q.bundle.1 Q.bundle.2)) *
        along (snd J J ▷ _) (along (J ◁ s) (LineClass.mk Q.bundle.1 Q.bundle.2))
    have hw : ∀ φ : J ⊗ J ⟶ J,
        φ ▷ Over.mk b = lift (fst (J ⊗ J) _ ≫ φ) (snd (J ⊗ J) (Over.mk b)) := fun φ ↦ by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hQ, hw, hw, hw, hval, hval, hval, ← hleft, ← comp_mul, Hom.mul_def, lift_fst_snd,
      Category.id_comp]
  refine ⟨Q, ⟨hzero, fun T L hL ↦ ?_⟩, fun T g g' ↦ ?_, fun S a ↦ ?_⟩
  · set l := LineClass.mk L.bundle.1 L.bundle.2 with hl
    have hl₀ : along (lift (toUnit T ≫ η[J]) (𝟙 T)) l = 1 :=
      mk_eq_one_iff.2 ⟨L.rigidification⟩
    have hc : along (sectionAlong x T) (along (f ▷ T) l) = 1 := by
      rw [along_along, ← hl₀]
      congr 1
      rw [sectionAlong]
      apply CartesianMonoidalCategory.hom_ext <;> simp [hfx]
    obtain ⟨a, ha⟩ := hexists T _ (L.bundle.2.pullback (f ▷ T).left) hc
      (hdeg L.bundle.2 hL)
    change along (X ◁ a) u = along (f ▷ T) l at ha
    refine ⟨a, isomorphic_of_mk_eq ?_, fun b hb ↦ hinj T ?_⟩
    · rw [mk_pullback, hQ, ← hl, ← div_eq_one]
      refine eq_one_of_additive hu hexists hinj hdeg₀ hone hcrit hfx _ ?_ ?_
        fun K _ b t S g g' r ↦ ?_
      · rw [along_div, hval, hl₀, div_one]
        have := hleft (1 : T ⟶ J) 1 (𝟙 T ≫ a)
        rw [_root_.one_mul, left_eq_mul, Hom.one_def] at this
        exact this
      · rw [along_div, hres, ha, div_self']
      · have hLt :=
          along_lift_mul_of_isPicZero (L.bundle.2.pullback (J ◁ t).left) (hL K b t) g g' r
        change along (lift (g * g') r) (along (J ◁ t) l) =
          along (lift g r) (along (J ◁ t) l) * along (lift g' r) (along (J ◁ t) l) at hLt
        simp only [along_along, lift_whiskerLeft] at hLt
        rw [along_div, along_div, along_div, hval, hval, hval, hleft, hLt, div_mul_div_comm]
    · obtain ⟨e, -⟩ := hb
      have hbl : along (J ◁ b) β = l := by
        rw [← hQ, ← mk_pullback]
        exact mk_eq_mk_iff.2 ⟨e⟩
      dsimp only
      rw [ha, ← hres b, hbl]
  · refine (mk_eq_mk_iff (hL := (Q.pullback (g * g')).bundle.2)
      (hM := (Q.pullback g).bundle.2.tensorObj (Q.pullback g').bundle.2)).1 ?_
    change along (J ◁ (g * g')) (LineClass.mk Q.bundle.1 Q.bundle.2) =
      along (J ◁ g) (LineClass.mk Q.bundle.1 Q.bundle.2) *
        along (J ◁ g') (LineClass.mk Q.bundle.1 Q.bundle.2)
    rw [hQ]
    have hw : ∀ c : T ⟶ J, J ◁ c = lift (fst J T) (snd J T ≫ c) := fun c ↦ by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hw, hw, hw, comp_mul, hright]
  · refine (mk_eq_mk_iff (hL := U.bundle.2.pullback _)
      (hM := (Q.bundle.2.pullback _).pullback _)).1 ?_
    change along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) =
      along (f ▷ S) (along (J ◁ a) (LineClass.mk Q.bundle.1 Q.bundle.2))
    rw [hQ, hres, hu]

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
