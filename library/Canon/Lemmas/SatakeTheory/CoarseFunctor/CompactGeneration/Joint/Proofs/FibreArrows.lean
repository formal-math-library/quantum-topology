import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.RootWeight
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ChartActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.DeepTorsors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.FibreCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.FrameLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.UniversalArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.CoproductDerivations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeVersal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Proofs.InverseImage

/-!
# Universal arrows from the good bundles to the charts of the gerbe

On the chart of framed bundles in the gerbe of square roots of the determinant line take the complex
of D-modules that a good bundle gives.  On the coproduct with a smooth chart with coordinates it has
a universal arrow to inverse image from that chart, if the twist of the frames is large and the
weight of the bundle is large compared with its exponents.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isUniversalArrowTo_of_isContracting`: the arrow, if the
  good bundle is contracted at the points of the second chart where there is no frame.
* `SatakeTheory.CoarseFunctor.Joint.exists_universalArrow_goodBundle`: this holds for large twists.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ComplexShape TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry LanglandsStatement
open HopfAlgebra (IsSelfPairing PointDerivation adjointCoact)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.FamilyDerivation (ofSource ofTarget)
open SatakeTheory.CoarseFunctor.Fibres SatakeTheory.CoarseFunctor.Presentation
open SatakeTheory.CoarseFunctor.Point (IsContracting operatorAction)
open SatakeTheory.CoarseFunctor.Spencer

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {p b d : SquareRootPoint L}
  {i : p ⟶ d} {j : b ⟶ d}

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- A coproduct in the gerbe with a point that lifts along square-zero thickenings is smooth over
the other point. -/
theorem smooth_of_coproduct [Algebra.FiniteType k p.point.algebra]
    [Algebra.FiniteType k d.point.algebra] (hb : (squareRootGerbe L).HasInfinitesimalLifting b)
    (hd : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
      ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂) : i.point.map.hom.toRingHom.Smooth := by
  have h : i.point.map.hom.toRingHom.FormallySmooth :=
    ClassicalPrestack.formallySmooth_of_coproduct (X := squareRootGerbe L) hb j i fun _ f g => by
      obtain ⟨s, hs, hu⟩ := hd g f
      exact ⟨s, hs.symm, fun s' hs' => hu s' hs'.symm⟩
  let _ : Algebra p.point.algebra d.point.algebra := i.point.map.hom.toRingHom.toAlgebra
  have : IsScalarTower k p.point.algebra d.point.algebra :=
    .of_algebraMap_eq fun r => (i.point.map.hom.commutes r).symm
  have : IsNoetherianRing p.point.algebra := Algebra.FiniteType.isNoetherianRing k _
  have : Algebra.FiniteType p.point.algebra d.point.algebra :=
    .of_restrictScalars_finiteType k _ _
  exact ⟨h, Algebra.FinitePresentation.of_finiteType.1 this⟩

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The universal arrow on the coproduct of two charts** from a good bundle that is contracted at
the points of the second chart where there is no frame. -/
theorem exists_isUniversalArrowTo_of_isContracting (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    -- the source
    {m : ℤ} {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a} {P : Restriction C p.point}
    {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
    {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root} (hp : IsGerbeChart Q P v y δ)
    [Algebra.Smooth k p.point.algebra] [Module.Finite p.point.algebra (Atiyah P.family)]
    [Module.Projective p.point.algebra (Atiyah P.family)]
    -- the target
    {B : Restriction C b.point} [Algebra.Smooth k b.point.algebra] {N₀ : ℕ}
    (cB : CoordinateSystem k b.point.algebra (Fin N₀)) {𝔟 : Type u} [LieRing 𝔟] [LieAlgebra k 𝔟]
    [Module.Finite k 𝔟] {η : 𝔟 →ₗ⁅k⁆ Atiyah B.family} (hη : IsConstantAlgebra η) {a₁ : ℕ} {m₁ : ℤ}
    {v₁ : Fin a₁ → B.family.P₀.rows c × B.family.P₁.rows c}
    (hB : Function.Surjective (B.family.cech c m₁)) (hv₁ : B.family.IsFrame c m₁ v₁) {δ₁ : b.root}
    (hδ₁ : Submodule.span ((bunStack X _).p.obj b.point) {δ₁} = ⊤)
    -- the coproduct
    (hd : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
      ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂) [Algebra.Smooth k d.point.algebra]
    (hi : i.point.map.hom.toRingHom.Smooth) (hj : j.point.map.hom.toRingHom.Flat)
    -- the open locus of the target
    {κ : Type} [Finite κ] {h : κ → b.point.algebra}
    (hh : ∀ l {S : Type u} [CommRing S] [Algebra k S] {f : b.point.algebra →ₐ[k] S}
      {T : TwoChartTorsor H C.toTwoChartCurve S}, TwoChartTorsor.Hom f B.family T →
        IsUnit (f (h l)) → Function.Surjective (T.cech c (m - 1)) ∧
          ∃ v₀ : Fin a → T.P₀.rows c × T.P₁.rows c, T.IsFrame c m v₀)
    (hspan : Ideal.span (Set.range fun l => j.point.map.hom (h l)) = ⊤)
    -- the bundles
    (I : Ideal C.toTwoChartCurve.A₀) [Module.Finite k (C.toTwoChartCurve.A₀ ⧸ I)] {e : ℤ} {l q : ℕ}
    [Module.Finite p.point.algebra (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    [Module.Projective p.point.algebra (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    (hcontr : ∀ t : b.point.algebra →ₐ[k] k, (∀ i, t (h i) = 0) → ∃ ξ : Atiyah B.family,
      IsContracting (RingHom.ker t) (GoodBundle hv₁ (rootForm B hδ₁) I e l q) ξ) :
    ∃ (N : DerivedCategory (ModuleCat.{u} (differentialOperators k b.point.algebra)))
      (η : (derivedPullback i.point.map.hom).obj (DerivedCategory.Q.obj ((spencerComplex
        (operatorAction k p.point.algebra (Atiyah P.family)) (GoodBundle hp.isFrame
          (rootForm P hp.span_eq_top) I e l q)).extend embeddingDownNat)) ⟶
            (derivedPullback j.point.map.hom).obj N),
      (derivedPullback j.point.map.hom).IsUniversalArrowTo η := by
  have h₀ := hp.exists_isConstantAlgebra hc
  obtain ⟨θ, hθ, hθv, hθδ, hθy⟩ := h₀
  obtain ⟨D⟩ : Nonempty (Restriction C d.point) := ⟨restriction C d.point⟩
  have hij := bijective_ofTarget_of_coproduct (isUnit_iff_ne_zero.2 two_ne_zero) P B D hd
  have h₁ := exists_prod_lift hij hθ hη
  obtain ⟨φ, hφi, hφj, -⟩ := h₁
  -- the algebras
  let _ : Algebra p.point.algebra d.point.algebra := i.point.map.hom.toRingHom.toAlgebra
  let _ : Algebra b.point.algebra d.point.algebra := j.point.map.hom.toRingHom.toAlgebra
  have : IsScalarTower k p.point.algebra d.point.algebra :=
    .of_algebraMap_eq fun r => (i.point.map.hom.commutes r).symm
  have : IsScalarTower k b.point.algebra d.point.algebra :=
    .of_algebraMap_eq fun r => (j.point.map.hom.commutes r).symm
  have : Algebra.Smooth p.point.algebra d.point.algebra := hi
  have : Module.Flat b.point.algebra d.point.algebra := hj
  -- the derivations over the source
  have h₂ := exists_isBaseChange_derivation (R₁ := p.point.algebra) (fun _ => rfl) hij hη
    (ψ := fun y => φ (0, y)) (fun y => (hφi _).trans
      ((congrArg _ θ.map_zero).trans (map_zero (ofSource _)))) fun y => hφj _
  obtain ⟨κ₀, hκ₀, hκ⟩ := h₂
  -- the actions
  let _ : LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) k := trivialLieRingModule _ _
  have hk : ∀ (x : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) (t : k), ⁅x, t⁆ = 0 :=
    fun _ _ => rfl
  have := lieRinehartRing_of_trivial hk
  let θ' : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟 →ₗ⁅k⁆ Atiyah P.family :=
    θ.comp (LieHom.fst k _ _)
  let _ : LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) p.point.algebra :=
    LieRingModule.compLieHom _ θ'
  have hA : ∀ (x : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) (r : p.point.algebra),
    ⁅x, r⁆ = ⁅θ' x, r⁆ := fun _ _ => rfl
  have : IsFlatConnection k (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) p.point.algebra :=
    isFlatConnection_of_lieHom (S := p.point.algebra) hA hk
  let _ : LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) d.point.algebra :=
    LieRingModule.compLieHom _ φ
  have hC : ∀ (x : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) (r : d.point.algebra),
    ⁅x, r⁆ = ⁅φ x, r⁆ := fun _ _ => rfl
  have : IsFlatConnection k (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) d.point.algebra :=
    isFlatConnection_of_lieHom (S := d.point.algebra) hC hk
  have : IsEquivariantModule d.point.algebra (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      d.point.algebra := isEquivariantModule_of_lieHom hC hC
  have : IsEquivariantModule p.point.algebra (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      d.point.algebra := isEquivariantModule_of_algebraMap fun x r =>
    LinearMap.congr_fun (congrArg FamilyDerivation.base (hφi x)) r
  let E := GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q
  let _ : Module k E := Module.compHom E (algebraMap k p.point.algebra)
  have : IsScalarTower k p.point.algebra E := ⟨fun t r x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let _ : LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) E :=
    LieRingModule.compLieHom _ θ'
  have hE : ∀ (x : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) (r : E), ⁅x, r⁆ = ⁅θ' x, r⁆ :=
    fun _ _ => rfl
  have : IsFlatConnection k (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) E :=
    isFlatConnection_of_lieHom (S := p.point.algebra) hE hk
  have : IsEquivariantModule p.point.algebra (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) E :=
    isEquivariantModule_of_lieHom hE hA
  let ρ := ConstantAction.ofDerivations k p.point.algebra d.point.algebra
    (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) hk
  have h₃ := exists_inverseImage_iso (F := derivedPullback i.point.map.hom)
    (isInverseImageAlong_derivedPullback i.point.map.hom) hk (IsConstantAlgebra.isBaseChange hθ) hA
    hE ρ (fun _ => rfl)
    (fun x s => LinearMap.congr_fun (congrArg FamilyDerivation.base (hφi x)) s) hκ
    (fun y => Subtype.ext (LinearMap.ext fun s => (hκ₀ y s).symm))
  obtain ⟨Z, hZ, hZ', ⟨r, hr⟩, ⟨ι⟩⟩ := h₃
  have h₄ := finite_homology_of_isGerbeChart hc hσ hp hθv hθδ hθy cB hη hB hv₁ hδ₁ D hd rfl rfl
    hφi hφj hh hspan I e l q hcontr hE ρ rfl fun _ _ => rfl
  have h₅ := exists_isUniversalArrowTo_of_finite_homology cB Z hr h₄
  obtain ⟨N, ν, hν⟩ := h₅
  exact ⟨N, ι.hom ≫ ν, (Functor.IsUniversalArrowTo.precomp_iff ι.hom ν).2 hν⟩

/-- **Universal arrows from the good bundles of large weight** on the charts of framed bundles at
large twists. -/
theorem exists_universalArrow_goodBundle [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hdet : (Matrix.of c).det = 1) {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    {r : ℕ} (e : Module.Basis (Fin r) k (PointDerivation k H))
    {f : Fin r → Fin r → H} (hf : ∀ j, adjointCoact k H (e j) = ∑ i, e i ⊗ₜ f i j)
    (hdetf : (Matrix.of f).det = 1) (hL : IsDetLine L) :
    ∃ c₀ : ℕ, ∀ A : ℕ, ∃ m₀ : ℤ, ∀ m ≥ m₀,
      -- the source
      ∀ {a : ℕ} (_ : IsFrameLength C.toTwoChartCurve c m a)
      {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L}
      {P : Restriction C p.point} {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
      {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root} (hp : IsGerbeChart Q P v y δ)
      [Algebra.Smooth k p.point.algebra] [Module.Finite p.point.algebra (Atiyah P.family)]
      [Module.Projective p.point.algebra (Atiyah P.family)]
      (_ : (squareRootGerbe L).HasInfinitesimalLifting p)
      -- the target
      {b : SquareRootPoint L} {B : Restriction C b.point} [Algebra.Smooth k b.point.algebra]
      (_ : (squareRootGerbe L).HasInfinitesimalLifting b)
      {N₀ : ℕ} (_ : CoordinateSystem k b.point.algebra (Fin N₀))
      {𝔟 : Type u} [LieRing 𝔟] [LieAlgebra k 𝔟] [Module.Finite k 𝔟] {η : 𝔟 →ₗ⁅k⁆ Atiyah B.family}
      (_ : IsConstantAlgebra η) {a₁ : ℕ} {m₁ : ℤ}
      {v₁ : Fin a₁ → B.family.P₀.rows c × B.family.P₁.rows c}
      (_ : B.family.IsFrame c m₁ v₁) (_ : Function.Surjective (B.family.cech c m₁)) {δ₁ : b.root}
      (_ : Submodule.span ((bunStack X _).p.obj b.point) {δ₁} = ⊤)
      -- their coproduct
      {d : SquareRootPoint L} {i : p ⟶ d} {j : b ⟶ d} (_ : ∀ {z : SquareRootPoint L}
        (f₁ : p ⟶ z) (f₂ : b ⟶ z), ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂)
      [Algebra.Smooth k d.point.algebra]
      -- the bundle
      (I : Ideal C.toTwoChartCurve.A₀) [Module.Finite k (C.toTwoChartCurve.A₀ ⧸ I)] {l₀ l₁ : ℤ}
      {l q : ℕ} [Module.Finite p.point.algebra
        (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I l₀ l q)]
      [Module.Projective p.point.algebra
        (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I l₀ l q)],
      c₀ * |l₀| + |l₁| < l → q = l₁ + l * A →
      ∃ (N : DerivedCategory (ModuleCat.{u} (differentialOperators k b.point.algebra)))
        (η : (derivedPullback i.point.map.hom).obj (DerivedCategory.Q.obj ((spencerComplex
          (operatorAction k p.point.algebra (Atiyah P.family)) (GoodBundle hp.isFrame
            (rootForm P hp.span_eq_top) I l₀ l q)).extend embeddingDownNat)) ⟶
              (derivedPullback j.point.map.hom).obj N),
        (derivedPullback j.point.map.hom).IsUniversalArrowTo η := by
  have hf₀ := Lambda.coeff_adjointComodule_eq e hf
  subst hf₀
  have h₀ := exists_isContracting_goodBundle hμ C.toTwoChartCurve hc htop hdet e hf hdetf
  obtain ⟨c₀, h₀⟩ := h₀
  refine ⟨c₀, fun A => ?_⟩
  have h₀ := h₀ A
  obtain ⟨m₀, h₀⟩ := h₀
  refine ⟨m₀, ?_⟩
  intro m hm a ha Q p P v y δ hp _ _ _ hp₀ b B _ hb₀ N₀ cB 𝔟 _ _ _ η hη a₁ m₁ v₁ hv₁ hB
    δ₁ hδ₁ d i j hd _ I _ l₀ l₁ l q _ _ hl hq
  obtain ⟨D⟩ : Nonempty (Restriction C d.point) := ⟨restriction C d.point⟩
  have h₁ := ha.exists_openLocus hc hdet B.family
  obtain ⟨s, hs, hfr⟩ := h₁
  have h₂ := (hs (B.hom D j.point)).1 ((P.hom D i.point).surjective_cech hc hp.surjective_cech)
  have hr : (Set.range fun l => (s.equivFin.symm l : b.point.algebra)) = s := by
    ext x
    exact ⟨fun ⟨l, hl⟩ => hl ▸ (s.equivFin.symm l).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have h₃ : Ideal.span (Set.range fun l => j.point.map.hom (s.equivFin.symm l).1) = ⊤ := by
    rw [← h₂, ← hr, ← Set.range_comp]
    rfl
  have h₄ : ∀ {z : SquareRootPoint L} (f₁ : b ⟶ z) (f₂ : p ⟶ z),
      ∃! s : d ⟶ z, j ≫ s = f₁ ∧ i ≫ s = f₂ := fun f₁ f₂ => by
    simpa only [and_comm] using hd f₂ f₁
  refine exists_isUniversalArrowTo_of_isContracting hc hσ hp cB hη hB hv₁ hδ₁ hd
    (smooth_of_coproduct hb₀ hd) (smooth_of_coproduct hp₀ h₄).flat
    (h := fun l => (s.equivFin.symm l : b.point.algebra))
    (fun l {S} _ _ f T h hu => ⟨(hs h).2 ?_, hfr _ (s.equivFin.symm l).2 h hu⟩) h₃ I
    fun t ht => ?_
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨_, (s.equivFin.symm l).2, rfl⟩) hu
  · obtain ⟨F, ⟨g⟩⟩ := B.family.exists_hom t
    refine h₀ m hm (hη.isVersal g) (fun hF => ?_) hv₁ hB (fun hx => ?_) I hl hq
    · refine bot_ne_top ((Ideal.span_eq_bot.2 ?_).symm.trans ((hs g).1 hF))
      rintro _ ⟨x, hx, rfl⟩
      simpa using ht (s.equivFin ⟨x, hx⟩)
    · exact two_mul_apply_rootForm e hL B hδ₁ g hx

end SatakeTheory.CoarseFunctor.Joint
