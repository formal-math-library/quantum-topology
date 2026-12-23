/-
The twist of the quantum group near a commuting pair.
-/
import Canon.Lemmas.RingTheory.BaseChangeHom
import Canon.Lemmas.StatementNotions.GenusOne.CentreLaws
import Canon.Lemmas.StatementNotions.GenusOne.CentreScalars
import Canon.Lemmas.StatementNotions.GenusOne.CentreTwist
import Canon.Lemmas.StatementNotions.GenusOne.LegTwist
import Canon.Lemmas.StatementNotions.GenusOne.LoopFunctional
import Canon.Lemmas.StatementNotions.GenusOne.LoopTwist
import Canon.Lemmas.StatementNotions.GenusOne.MomentFactor
import Canon.Lemmas.StatementNotions.GenusOne.MomentSpan
import Canon.Lemmas.StatementNotions.GenusOne.PairRing
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixTwist
import Canon.Lemmas.StatementNotions.GenusOne.TraceTwist

/-!
# The twist of the quantum group near a commuting pair

Let `S` be a complete local ring of functions near a commuting pair.  Over `S` the moduli algebra of
the punctured torus is a matrix algebra.  One loop of the torus gives an action of the quantum group
at a root of unity on `S ^ n`, and the dual of `S ^ n` is free over the quantum group, with one
generator `p`.  The boundary gives a second action, and with it an automorphism `θ` of the quantum
group over `S`: the moduli algebra modulo the moment ideal is dual to the twisted cocentre of `θ`.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_twist`: the automorphism `θ`.  It fixes the
  quantum traces, and the other loop intertwines it with the identity on the objects.
* `StatementNotions.GenusOne.exists_mul_mem_of_twistedCommutators`: there is no torsion near the pair
  if there is none in the twisted cocentre.
-/

open AffineGroup IsLocalRing Module TensorProduct QuantumGroup WithConv
open ChainFactorization ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs ShortProofs.GoodLocus StatementNotions.AzumayaFibre
open StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}
  {D : RibbonDatum G ℂ q} {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
  {j₀ : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

/-- The values of a homomorphism of the quantum group on the functions of `G`. -/
theorem HalfRMatrix.IsClassicalMap.apply_eq (hj₀ : P.IsClassicalMap hq.1 j₀) {B : Type*} [Ring B]
    [Algebra ℂ B] {F : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B}
    {w : ClassicalFunctions G →ₐ[ℂ] B}
    (hw : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (ψ : Module.Dual ℂ V.V),
      entriesOf (secondLeg _ F (P.matrix (pullFree hq.1 V))) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
        w (ClassicalFunctions.coeff V v ψ)) (f) : F (j₀ f) = w f := by
  refine span_coeffAt (LinearMap.eqLocus (F.comp j₀).toLinearMap w.toLinearMap)
    (fun M hM φ v => ?_) f
  have : Module.Finite ℂ (toClassicalRep G M hM).V := inferInstanceAs (Module.Finite ℂ M.V)
  have h := hw (toClassicalRep G M hM) v φ
  exact (congrArg F (hj₀ (toClassicalRep G M hM) v φ)).trans ((entriesOf_map _ _ _).symm.trans h)

/-- **The twist of the quantum group near a commuting pair.** -/
theorem HalfRMatrix.IsRMatrix.exists_twist (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    -- the commuting pair
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ) {t : Multiplicative Λ →* ℂˣ}
    (ht : ∀ f x, φ₀ f = AddMonoidAlgebra.single x 1 →
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) = ((t (.ofAdd x))⁻¹ ^ 2 : ℂˣ))
    -- the local ring
    {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S] {ε : S →ₐ[ℂ] ℂ}
    (hε : ∀ f, ε (algebraMap _ S f) = χ f)
    -- the twist of the local ring
    {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : IsLowerFactor (maximalIdeal S) (x * y * x⁻¹ * y⁻¹) u) {ψ : S ≃ₐ[ℂ] S}
    (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹)
    (hJ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f))
    -- the quantum group over a base ring
    {Z R A : Type*} [CommRing Z] [Algebra ℂ Z]
    [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [Module.Finite Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : (IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range =
      powerPart G q) (hj₀ : P.IsClassicalMap hq.1 j₀) (hj₀' : Function.Injective j₀)
    {i₀ : ClassicalFunctions G → Z} (hi₀ : ∀ f, algebraMap Z _ (i₀ f) = j₀ f)
    [CommRing R] [Algebra ℂ R] [Algebra Z R] [Ring A] [Algebra R A] [Algebra Z A]
    [IsScalarTower Z R A] {j : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[Z] A}
    (hj : IsBaseChange R j.toLinearMap) [Algebra R S] [Algebra Z S] [IsScalarTower Z R S]
    [IsScalarTower ℂ R S] [IsScalarTower ℂ Z S]
    {i : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] S ⊗[R] A} (hi : ∀ u, i u = 1 ⊗ₜ j u)
    (hix : ∀ f, algebraMap Z S (i₀ f) = x.hom f)
    (hit : ∀ z y, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.K ℂ _ q (orderOf q • y) → ε (algebraMap Z S z) = t (.ofAdd y)) :
    letI := Fr.toRingHom.toAlgebra' hc
    ∃ (n : ℕ) (e : moduliAlgebra D 1 →ₐ[FramedRing (ClassicalFunctions G) 1] End S (Fin n → S))
      (p : Dual S (Fin n → S)) (l : S ⊗[R] A →ₐ[S] End S (Fin n → S))
      (τ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] S ⊗[R] A)
      (θ : S ⊗[R] A ≃+* S ⊗[R] A), 0 < n ∧ IsBaseChange S e.toLinearMap ∧
      (Function.Bijective fun f => p ∘ₗ l f) ∧ (∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧
      (∀ u, θ (1 ⊗ₜ j u) = τ u) ∧
      (∀ f, p ∘ₗ l f ∈ dualSpan e (momentIdeal D 1) ↔
        f ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)) ∧
      -- the class functions
      (∀ V, τ (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)) =
        i (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))) ∧
      -- the other loop
      ∀ (V : FreeLusztigRep G ℂ q) (Δ : S ⊗[R] A →ₐ[ℂ] End ℂ V.obj.V ⊗[ℂ] (S ⊗[R] A)),
        (∀ s, Δ (s ⊗ₜ 1) = 1 ⊗ₜ (s ⊗ₜ 1)) →
        (∀ u, Δ (i u) = secondLeg _ i (firstLeg (weightAction D V.obj) u)) →
        ∃ Θ : (End ℂ V.obj.V ⊗[ℂ] (S ⊗[R] A))ˣ,
          (∀ u, Θ * Δ (τ u) = secondLeg _ τ (firstLeg (weightAction D V.obj) u) * Θ) ∧
          Θ * secondLeg _ i (P.matrix V) = secondLeg _ τ (P.matrix V) * Θ := by
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  obtain ⟨hΔ, hZS, V₀, hρ⟩ := hj₀.exists_centre_laws hj₀' hP hR hD hZ'
  have hb := hD.bicharacter_nsmul_left hq.1
  have := henselianLocalRing_of_isAdicComplete (S := S)
  have hεm : RingHom.ker ε = maximalIdeal S :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε fun c => ⟨algebraMap ℂ S c, by simp⟩)
  have hS : RingHom.ker χ ≤ (maximalIdeal S).comap (algebraMap _ S) := fun f hf => by
    rw [Ideal.mem_comap, ← hεm]
    exact (hε f).trans hf
  let _ := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) (moduliAlgebra D 1) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  obtain ⟨n, e, hn, he⟩ := exists_isBaseChange_moduliAlgebra hD hFr hc (fun f hf => hχ hf) hS
  have : NeZero n := ⟨hn.ne'⟩
  let B := End S (Fin n → S)
  let e' : moduliAlgebra D 1 →ₐ[ℂ] B := e.restrictScalars ℂ
  have he' (f) : e' (Fr f) = algebraMap S B (algebraMap _ S f) :=
    (e.commutes f).trans (IsScalarTower.algebraMap_apply _ S B f)
  have hinj : Function.Injective (algebraMap S B) := FaithfulSMul.algebraMap_injective S B
  -- the two loops of the quantum group
  obtain ⟨l₀, m, c, d, ⟨hl, hlc, hlt⟩, hm, hmd, hd1⟩ :=
    hP.exists_loop_moment hq.1 hφ₀ hb hFr hχ ht hS he'
  have hcomm : (commutatorProduct (universalPoint (ClassicalFunctions G) 1)).map
      (IsScalarTower.toAlgHom ℂ _ S) = x * y * x⁻¹ * y⁻¹ := by
    simp [commutatorProduct, commutatorElement_def, hx, hy]
  have hlx (f) : l₀ (j₀ f) = algebraMap S B (x.hom f) :=
    hj₀.apply_eq (w := (IsScalarTower.toAlgHom ℂ S B).comp x.hom) (fun V _ v ψ => by
      obtain ⟨_, h⟩ := id hFr
      rw [hl, entriesOf_map, hx]
      exact (congrArg e' (h V ‹_› 0 v ψ).1.symm).trans (he' _)) f
  have hmx (f) : m (j₀ f) = algebraMap S B ((x * y * x⁻¹ * y⁻¹).hom f) :=
    hj₀.apply_eq (w := (IsScalarTower.toAlgHom ℂ S B).comp (x * y * x⁻¹ * y⁻¹).hom)
      (fun V _ v ψ => by
        rw [hm, ← hcomm]
        exact (coef_secondLeg_momentMatrix_pullFree hFr hb e' V v ψ).trans (he' _)) f
  obtain ⟨u', hu', hcoef⟩ := hP.exists_isLowerFactor hb hFr (hχ.trans hS) hinj he' hm hmd hd1
  obtain rfl : u' = u := IsLowerFactor.eq (m := maximalIdeal S) (fun f => by
    have h1 := hS (hχ (Ideal.subset_span ⟨f, rfl⟩))
    rw [← hcomm]
    rwa [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply] at h1) (hcomm ▸ hu') hu
  obtain ⟨-, -, p, -, -, hpu⟩ := id hu
  -- the centre
  have hlz (z) : l₀ (algebraMap Z U z) = algebraMap S B (algebraMap Z S z) :=
    hj₀.apply_algebraMap_eq hj₀' hP hinj hlx hlc hZ hZ' (ζ := IsScalarTower.toAlgHom ℂ Z S)
      (fun z f hz => by
        obtain rfl : z = i₀ f := hZ (hz.trans (hi₀ f).symm)
        exact hix f) (fun z y hz => by
        rw [← hεm, RingHom.mem_ker, map_sub, sub_eq_zero]
        refine (hit z y hz).trans ?_
        have h1 : (c (.ofAdd y) : S) - algebraMap ℂ S (t (.ofAdd y)) ∈ maximalIdeal S := by
          rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
          exact hlt _
        rw [← hεm, RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.commutes] at h1
        exact h1.symm) z
  -- the quantum group over `S`
  obtain ⟨l, hlj⟩ := hj.exists_algHom_tensor (S := S) (l := (l₀ : U →+* B)) hlz
  have hiz (z) : i (algebraMap Z U z) = algebraMap S _ (algebraMap Z S z) := by
    rw [hi, AlgHom.commutes, IsScalarTower.algebraMap_apply Z R A,
      IsScalarTower.algebraMap_apply Z R S, ← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply R S (S ⊗[R] A)]
  have hispan : Submodule.span S (Set.range i) = ⊤ :=
    eq_top_iff.2 fun x _ => mem_span_range_of_isBaseChange hj hi x
  have : Module.Finite R A := .equiv hj.equiv
  have hli (u) : l (i u) = l₀ u := (congrArg l (hi u)).trans (hlj u)
  have hinj' : Function.Injective (algebraMap S (S ⊗[R] A)) :=
    Function.Injective.of_comp (f := l) (by
      convert hinj using 1
      exact funext l.commutes)
  have hij (f) : i (j₀ f) = algebraMap S _ (x.hom f) := by rw [← hi₀, hiz, hix]
  have hspan : Submodule.span S (Set.range e') = ⊤ := by
    refine eq_top_iff.2 fun b hb => ?_
    clear hb
    induction b using he.inductionOn with
    | zero => exact zero_mem _
    | tmul a => exact Submodule.subset_span ⟨a, rfl⟩
    | smul s b hb => exact Submodule.smul_mem _ s hb
    | add b b' hb hb' => exact add_mem hb hb'
  have hiK (y) : ∃ z, algebraMap Z U z = Uq.latticeSpecialization.K ℂ _ q (orderOf q • y) :=
    hZ'.ge (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨y, rfl⟩))
  obtain ⟨p₀, hp₀⟩ := hj₀.exists_bijective_comp hP hD hFr (fun f hf => hχ hf) (ε := (ε : S →+* ℂ))
    (fun c => ⟨algebraMap ℂ S c, by simp⟩) hε he' hspan hl hispan (fun f => by rw [hij, hx]; rfl)
    (fun y => by
      obtain ⟨z, hz⟩ := hiK y
      exact ⟨_, hz ▸ hiz z⟩) hli
  obtain ⟨r, hmr, hlr, hC⟩ := hR.exists_factor hb hl (fun y b => by
    rw [hlc]
    exact Algebra.commute_algebraMap_left _ _) hm fun y b => by
    rw [hmd]
    exact Algebra.commute_algebraMap_left _ _
  have hl₀ : (l.restrictScalars ℂ).comp i = l₀ := AlgHom.ext hli
  have hlr' (f u) : Commute (l f) (r u) := by
    have hf : f ∈ Submodule.span S (Set.range i) := hispan ▸ trivial
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, rfl⟩ := hf
      exact hli v ▸ hlr v u
    | zero => exact map_zero l ▸ Commute.zero_left _
    | add f g _ _ hf hg => exact map_add l f g ▸ hf.add_left hg
    | smul s f _ hf => exact map_smul l s f ▸ hf.smul_left s
  -- the twist
  obtain ⟨π, hπp, hπl, hπ⟩ := exists_dualProjection hp₀
  obtain ⟨τ, hτ⟩ := exists_algHom_antipode_eq (k := ℂ) (bijective_antipode G) hπl hπ hlr'
  have hτ' (u) : p₀ ∘ₗ l (τ (HopfAlgebra.antipode ℂ u)) = p₀ ∘ₗ r u := by rw [← hτ, hπp]
  have hψm (s) : ψ s - s ∈ maximalIdeal S := by
    have h1 : s - algebraMap ℂ S (ε s) ∈ maximalIdeal S := hεm ▸ by simp [RingHom.mem_ker]
    have h2 : ψ (s - algebraMap ℂ S (ε s)) ∈ maximalIdeal S :=
      fun hu => h1 ((isUnit_map_iff ψ _).1 hu)
    rw [map_sub, AlgEquiv.commutes] at h2
    simpa using sub_mem h2 h1
  have hic (y) : i (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S _ (c (.ofAdd y) : S) := by
    obtain ⟨z, hz⟩ := hiK y
    rw [← hz, hiz]
    refine congrArg _ (hinj ?_)
    rw [← hlz, hz, hlc]
  have hψτ (z) : τ (algebraMap Z U z) = ψ (algebraMap Z S z) ⊗ₜ 1 :=
    hj₀.twist_algebraMap hj₀' hP hR hpu hψ hψm hinj' hij hic hp₀ (hl₀ ▸ hmr) hlr' hmd hd1
      (by rwa [hpu]) hcoef hτ' (hZ'.le ⟨z, rfl⟩) (hiz z)
  -- the moment ideal
  have hI : Ideal.span (e '' (momentIdeal D 1 : Set (moduliAlgebra D 1))) =
      Ideal.span (m '' {u | Coalgebra.counit (R := ℂ) u = 0}) :=
    P.span_image_momentIdeal hq.1 (e := e') hm (ε := Bialgebra.counitAlgHom ℂ U)
      (fun V => by
        have h (X) (hX : secondLeg (End ℂ V.obj.V) ((Algebra.ofId ℂ U).comp
            (Bialgebra.counitAlgHom ℂ U)) X = 1) :
            secondLeg (End ℂ V.obj.V) (Bialgebra.counitAlgHom ℂ U) X = 1 := by
          rw [← map_one (secondLeg (End ℂ V.obj.V) (Bialgebra.counitAlgHom ℂ U)), ← hX,
            ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
          congr 2
          ext u
          simp [Algebra.ofId_apply]
        rw [HalfRMatrix.matrix, map_mul, h _ (hR.isRMatrixOn V).counit_lower,
          h _ (hR.isRMatrixOn V).counit_upper, one_mul])
      (Uq.latticeSpecialization.exists_counit q (injective_rootSum_weightDatum G)).choose_spec.2.2
      fun y => by
        rw [hmd, ← map_one (algebraMap S B), ← map_add]
        refine .map _ (by_contra fun h => ?_)
        have h1 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 h)
        rw [map_add, map_one, hd1, one_add_one_eq_two] at h1
        have := charZero_of_injective_algebraMap (algebraMap ℂ (ResidueField S)).injective
        exact two_ne_zero h1
  obtain ⟨C, hCu, hC₀, hCl, hCm⟩ := hC V₀
  obtain ⟨θ, hθ, hθτ, hθI⟩ := exists_loop_twist hj hi hp₀ (hl₀ ▸ hmr) hlr' (bijective_antipode G)
    hτ' hψτ (fun s => Ideal.span_mono (by
      rintro _ ⟨f, rfl⟩
      exact ⟨i₀ f, by simp only [hix]⟩) (hJ s)) ε hΔ hZS hρ (hR.isRMatrixOn V₀)
    (((hR.isRMatrixOn V₀).isUnit_lower.map (secondLeg _ l₀)).mul hCu)
    ((hR.isRMatrixOn V₀).mul_tmul_eq hmr hlr hC₀ hCl (P.commute_twistSqInv D V₀) hCm).1 hI
  refine ⟨n, e, p₀, l, τ, θ, hn, he, hp₀, hθ, hθτ, hθI, fun V => ?_, fun V Δ hΔ hΔi => ?_⟩
  · obtain ⟨h1, h2⟩ := hP.map_antipode_quantumTrace hR hb hl hm hmr V
    refine hp₀.1 (Eq.trans ?_ ((hτ' _).trans ((congrArg (p₀ ∘ₗ ·) h2).trans ?_)))
    · exact congrArg (fun u => p₀ ∘ₗ l (τ u)) h1.symm
    · exact congrArg (p₀ ∘ₗ ·) (hli _).symm
  · obtain ⟨C, hCu, hC, hCl, hCm⟩ := hC V
    exact exists_loop_intertwiner hj hi hp₀ (hl₀ ▸ hmr) hlr' (bijective_antipode G).2 hτ' hθ hθτ
      (hR.isRMatrixOn V) (isUnit_twistSqInv D V) (P.commute_twistSqInv D V)
      (contractLegs_mul hb V (hR.act_lower V _) (hR.act_upper V _)) hCu hC
      (fun u => by rw [hl₀, hCl, hli]) (by rw [hl₀]; exact hCm) hΔ hΔi

omit hq in
/-- **No torsion near a commuting pair**, if there is none in the twisted cocentre. -/
theorem exists_mul_mem_of_twistedCommutators {S W F : Type*} [CommRing S] [IsLocalRing S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S]
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    (hS : RingHom.ker χ ≤ (maximalIdeal S).comap (algebraMap _ S)) [AddCommGroup W] [Module S W]
    [Module (FramedRing (ClassicalFunctions G) 1) W]
    [IsScalarTower (FramedRing (ClassicalFunctions G) 1) S W] [Module.Free S W] [Module.Finite S W]
    [Ring F] [Algebra S F] {p : Dual S W} {l : F →ₐ[S] End S W}
    (hp : Function.Surjective fun f => p ∘ₗ l f) {θ : F →+* F}
    {f : FramedRing (ClassicalFunctions G) 1} (hf : ∀ a : F,
      algebraMap _ S f • a ∈ twistedCommutators S θ → a ∈ twistedCommutators S θ) :
    letI := Fr.toRingHom.toAlgebra' hc
    ∀ {e : moduliAlgebra D 1 →ₐ[FramedRing (ClassicalFunctions G) 1] End S W},
      IsBaseChange S e.toLinearMap →
      (∀ f, p ∘ₗ l f ∈ dualSpan e (momentIdeal D 1) ↔ f ∈ twistedCommutators S θ) →
      ∀ {x : moduliAlgebra D 1}, Fr f * x ∈ momentIdeal D 1 →
        ∃ s, χ s ≠ 0 ∧ Fr s * x ∈ momentIdeal D 1 := by
  intro e he hθ x hx
  refine exists_mul_mem_momentIdeal_of_dualSpan hc hS he (fun φ hφ => ?_) hx
  obtain ⟨a, rfl⟩ := hp φ
  refine (hθ a).2 (hf a ((hθ _).1 ?_))
  rwa [map_smul, LinearMap.comp_smul]

end StatementNotions.GenusOne
