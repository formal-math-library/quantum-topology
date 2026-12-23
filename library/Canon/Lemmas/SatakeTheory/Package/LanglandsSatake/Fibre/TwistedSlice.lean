import Canon.Lemmas.LanglandsSatake.Fibre.TwistedArc
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ChartFrame
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimeGraph
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyTorsorSlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameGraft

/-!
# The twisted graphs at a root away from the origin

At `s ≠ 0` a polynomial loop is an arc and the window of `tᴺ (t - s)ᵃ` splits, so the twisted
graph of a loop `y` and an arc `η` is the jet of `ζ η` at `s`, `ζ` the arc of `y` there, beside
the lattice of `y` at the origin.

## Main definitions

* `LanglandsSatake.rootSlice`: the fibre of the graphs at coprime roots.

## Main results

* `LanglandsSatake.mem_frameGraph_iff_rootSplit`: the relation of a frame, split at the two roots.
* `LanglandsSatake.orth_twistedGraph_eq_rootGraph`: the equations of a twisted graph.
* `LanglandsSatake.isTwistedLoopGraph_iff_rootSlice`: the twisted graphs are the sums of loop
  lattices and jets.
* `LanglandsSatake.preimage_familyTorsor_root`: the fibre of the torsor away from the origin.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial Matrix

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Windows

variable {R : Type*} [CommRing R] [Nontrivial R] {n N a : ℕ} {s : R} {r q : R[X]}

/-- **The relation of a frame, split at coprime roots**: a frame congruent to `tᴺ Q` at `s`
relates the class `u` to its lattice at the origin and `Q u` at `s`. -/
theorem mem_frameGraph_iff_rootSplit (hs : IsUnit s) (hq : IsRootMultiplier N a s r q)
    {B Q : Matrix (Fin n) (Fin n) R[X]}
    (hBQ : ∀ b c, (X - C s) ^ (2 * a) ∣ B b c - X ^ N * Q b c)
    {u : Fin n × Fin (2 * a) → R} {w : Fin n × Fin (2 * (N + a)) → R} :
    Sum.elim u w ∈ frameGraph ((X - C s) ^ (2 * a)) (X ^ (2 * N)) (2 * a) (2 * (N + a)) B ↔
      ∃ m ∈ frameWindow ((X ^ N : R[X]) ^ 2) (2 * N) B, w = Sum.elim m
        ((u ᵥ* windowMatrix ((X - C s) ^ (2 * a)) (2 * a) (2 * a) Q) ᵥ*
          windowTranslation n (2 * a) s) ᵥ* rootSplit n N a (2 * (N + a)) s r q := by
  set f : R[X] := (X - C s) ^ a
  set F : R[X] := (X - C s) ^ (2 * a)
  set h : R[X] := X ^ N
  have hFf : F = f ^ 2 := pow_mul' _ 2 a
  have hf : f.Monic := (monic_X_sub_C s).pow a
  have hF : F.Monic := (monic_X_sub_C s).pow _
  have hFd : F.natDegree = 2 * a := by
    rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hK : (h ^ 2).Monic := (monic_X_pow N).pow 2
  have hKd : (h ^ 2).natDegree = 2 * N := by
    rw [(monic_X_pow N).natDegree_pow, natDegree_X_pow]
  have hG : ((h * f) ^ 2).Monic := ((monic_X_pow N).mul hf).pow 2
  have hGd : ((h * f) ^ 2).natDegree = 2 * (N + a) := by
    rw [((monic_X_pow N).mul hf).natDegree_pow, (monic_X_pow N).natDegree_mul hf, natDegree_X_pow,
      (monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]
  obtain ⟨q1, q2⟩ := hq
  have hco : IsCoprime (h ^ 2) F := by
    obtain ⟨v, hv⟩ := hs.exists_right_inv
    have hco : IsCoprime (X : R[X]) (X - C s) :=
      ⟨C v, -C v, by
        have h1 : C s * C v = 1 := by rw [← C_mul, hv, C_1]
        linear_combination h1⟩
    exact (hco.pow (m := N) (n := 2 * a)).pow_left
  have hW : ∀ v : Fin n × Fin (2 * a) → R,
      (fun b => taylor (-s) (windowLift n (2 * a) (v ᵥ* windowTranslation n (2 * a) s) b)) =
        windowLift n (2 * a) v := fun v => by
    rw [← windowLift_vecMul_windowTranslation, Matrix.vecMul_vecMul,
      windowTranslation_mul_neg, Matrix.vecMul_one]
  -- two vectors of polynomials with the same class at both roots
  have key : ∀ (P : Fin n → R[X]) (m : Fin n × Fin (2 * N) → R),
      windowRemainder F n (2 * a) P = u →
      (∀ b, h ^ 2 ∣ (B *ᵥ P) b - f * windowLift n (2 * N) m b) →
      windowRemainder (X ^ (2 * N) * F) n (2 * (N + a)) (B *ᵥ P) = Sum.elim m
        ((u ᵥ* windowMatrix F (2 * a) (2 * a) Q) ᵥ* windowTranslation n (2 * a) s) ᵥ*
          rootSplit n N a (2 * (N + a)) s r q := fun P m hP hm => by
    rw [vecMul_rootSplit, hW, vecMul_windowMatrix, windowLift_windowRemainder hF hFd,
      show X ^ (2 * N) * F = (h * f) ^ 2 by rw [mul_pow, hFf, pow_mul']]
    refine windowRemainder_congr hG hGd fun b => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, ← hFf]
    set m' := windowLift n (2 * N) m b
    set u' := windowLift n (2 * a) u
    refine hco.mul_dvd ?_ ?_
    · obtain ⟨c, hc⟩ := hm b
      obtain ⟨d, hd⟩ := q1
      refine ⟨c - f * d * m' - q * h * ((Q *ᵥ u') b %ₘ F), ?_⟩
      linear_combination hc - f * m' * hd
    · have hPu : ∀ c, F ∣ P c - u' c := fun c => by
        rw [show u' c = P c %ₘ F by
          simp only [u', ← hP, windowLift_windowRemainder hF hFd], modByMonic_eq_sub_mul_div,
          sub_sub_cancel]
        exact dvd_mul_right _ _
      have h1 : F ∣ (B *ᵥ P) b - h * (Q *ᵥ u') b := by
        have e : (B *ᵥ P) b - h * (Q *ᵥ u') b =
            ∑ c, ((B b c - h * Q b c) * P c + h * Q b c * (P c - u' c)) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [e]
        exact Finset.dvd_sum fun c _ => dvd_add ((hBQ b c).mul_right _) ((hPu c).mul_left _)
      obtain ⟨c, hc⟩ := h1
      obtain ⟨d, hd⟩ := hFf ▸ q2
      refine ⟨c - r * f * m' - h * d * ((Q *ᵥ u') b %ₘ F) + h * ((Q *ᵥ u') b /ₘ F), ?_⟩
      linear_combination hc - h * ((Q *ᵥ u') b %ₘ F) * hd -
        h * modByMonic_add_div ((Q *ᵥ u') b) F
  rw [mem_frameGraph_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨windowRemainder (h ^ 2) n (2 * N) (B *ᵥ ((r * f) • P)), ⟨_, rfl⟩,
      key P _ hP fun b => ?_⟩
    rw [windowLift_windowRemainder hK hKd, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    obtain ⟨d, hd⟩ := q1
    refine ⟨f * (r * f * (B *ᵥ P) b /ₘ h ^ 2) - d * (B *ᵥ P) b, ?_⟩
    linear_combination -(B *ᵥ P) b * hd - f * modByMonic_add_div (r * f * (B *ᵥ P) b) (h ^ 2)
  · rintro ⟨m, ⟨lam, hlam⟩, rfl⟩
    refine ⟨(q * h ^ 2) • windowLift n (2 * a) u + (r * f ^ 2 * f) • lam, ?_, ?_⟩
    · refine (windowRemainder_congr hF hFd fun b => ?_).trans (windowRemainder_windowLift hF hFd u)
      obtain ⟨d, hd⟩ := hFf ▸ q2
      rw [hFf] at hd ⊢
      refine ⟨d * windowLift n (2 * a) u b + r * f * lam b, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination windowLift n (2 * a) u b * hd
    · refine key _ m ?_ fun b => ?_
      · refine (windowRemainder_congr hF hFd fun b => ?_).trans
          (windowRemainder_windowLift hF hFd u)
        obtain ⟨d, hd⟩ := hFf ▸ q2
        rw [hFf] at hd ⊢
        refine ⟨d * windowLift n (2 * a) u b + r * f * lam b, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination windowLift n (2 * a) u b * hd
      · rw [← hlam, LinearMap.comp_apply, polyMulVec_apply, windowLift_windowRemainder hK hKd,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        obtain ⟨d, hd⟩ := q1
        refine ⟨q * (B *ᵥ windowLift n (2 * a) u) b + f * d * (B *ᵥ lam) b +
          f * ((B *ᵥ lam) b /ₘ h ^ 2), ?_⟩
        linear_combination f * (B *ᵥ lam) b * hd - f * modByMonic_add_div ((B *ᵥ lam) b) (h ^ 2)

end Windows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a : ℕ}

/-- **The equations of a twisted graph away from the origin**: those of the graph at coprime
roots of the lattice of `y` and the jet of `ζ η`. -/
theorem orth_twistedGraph_eq_rootGraph {s : k} (hs : IsUnit s) {r q : k[X]}
    (hq : IsRootMultiplier N a s r q) (j : Fin ρ.count) {y : LoopGroup k H k}
    (hy : ρ.IsBounded N y) {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]}
    (hB : scaledFrame N B = ρ.matrix y j) {ζ : ArcGroup k H k}
    (hζ : ∀ b c, (X - Polynomial.C s) ^ (2 * a) ∣ B b c -
      X ^ N * taylor (-s) (PowerSeries.trunc (2 * a) (ζ.val.ofConv (ρ.coeff j b c))))
    (η : ArcGroup k H k) :
    orth (twistedGraph ρ a (N + a) N j s B η) =
      relationComp (LinearMap.ker (Matrix.fromCols
          (1 : Matrix (ρ.Slots j (N + a)) (ρ.Slots j (N + a)) k)
          (rootCoordinates ρ (rfl : N + a = N + a) s r q j)).mulVecLin)
        (relationComp (splitEquations (graphSumMatrix (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
            (sumReindex ρ (rfl : N + a = N + a) j))
          (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
            ((ρ.jetMatrix j a).map (ArcGroup.jetPoint (ζ * η) (2 * a)))).mulVecLin)
          (orth (ρ.window N y j)))
          (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
            (slotTranslation ρ a s j)).mulVecLin)) := by
  classical
  set S := slotRootSplit ρ N a (N + a) s r q j
  set C' := (ρ.jetMatrix j a).map (ArcGroup.jetPoint (ζ * η) (2 * a))
  set T := slotTranslation ρ a s j
  let Q : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X] :=
    Matrix.of fun b c => taylor (-s) (PowerSeries.trunc (2 * a) (ζ.val.ofConv (ρ.coeff j b c)))
  have hT : slotTranslation ρ a (-s) j * T = 1 := by
    simpa using slotTranslation_mul_neg ρ a (-s) j
  have hJ : translatedJet ρ a j s ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a))) *
      ((windowMatrix ((X - Polynomial.C s) ^ (2 * a)) (2 * a) (2 * a) Q).submatrix
        (Equiv.ulift : ρ.Slots j a ≃ _) Equiv.ulift) * T = T * C' := by
    have hz : (ρ.jetMatrix j a).map (ArcGroup.jetPoint ζ (2 * a)) =
        (windowMatrix (X ^ (2 * a)) (2 * a) (2 * a)
          (Matrix.of fun b c => PowerSeries.trunc (2 * a) (ζ.val.ofConv (ρ.coeff j b c)))).submatrix
          Equiv.ulift Equiv.ulift :=
      map_jetMatrix_jetPoint ρ ζ fun b c i hi => by
        rw [Matrix.of_apply, PowerSeries.coeff_trunc, if_pos hi]
    have hQ : translatedJet ρ a j s ((ρ.jetMatrix j a).map (ArcGroup.jetPoint ζ (2 * a))) =
        (windowMatrix ((X - Polynomial.C s) ^ (2 * a)) (2 * a) (2 * a) Q).submatrix
          Equiv.ulift Equiv.ulift := by
      rw [hz, translatedJet_windowMatrix]
      rfl
    rw [← hQ, translatedJet_mul, map_jetMatrix_jetPoint_mul, translatedJet]
    simp only [Matrix.mul_assoc, hT, Matrix.mul_one, T, C']
  have key : ∀ x : ρ.Slots j a ⊕ ρ.Slots j (N + a) → k, x ∈ twistedGraph ρ a (N + a) N j s B η ↔
      ∃ m ∈ ρ.window N y j, x ∘ Sum.inr = Sum.elim m ((x ∘ Sum.inl) ᵥ* (T * C')) ᵥ* S := fun x => by
    rw [mem_twistedGraph_iff, mem_frameGraph_iff_rootSplit hs hq (Q := Q) hζ,
      frameWindow_eq_window ρ hy j hB]
    have hright : ∀ m : ρ.Slots j N → k,
        ((fun p => (Sum.elim m ((x ∘ Sum.inl) ᵥ* (T * C')) ᵥ* S) ⟨p⟩) :
            Fin (ρ.size j) × Fin (2 * (N + a)) → k) =
          Sum.elim (fun p => m ⟨p⟩) (((fun p => ((x ∘ Sum.inl) ᵥ* translatedJet ρ a j s
              ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)))) ⟨p⟩) ᵥ*
            windowMatrix ((X - Polynomial.C s) ^ (2 * a)) (2 * a) (2 * a) Q) ᵥ*
              windowTranslation (ρ.size j) (2 * a) s) ᵥ*
            rootSplit (ρ.size j) N a (2 * (N + a)) s r q := fun m => funext fun p => by
      simp only [S, slotRootSplit]
      rw [← hJ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      simp only [T, slotTranslation]
      rw [Matrix.submatrix_vecMul_equiv, Matrix.submatrix_vecMul_equiv,
        Matrix.submatrix_vecMul_equiv]
      refine congrFun (congrArg (· ᵥ* _) (funext fun i => ?_)) p
      rcases i with i | i <;> rfl
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hw⟩
      refine ⟨m, hm, funext fun p => ?_⟩
      exact (congrFun hw p.down).trans (congrFun (hright m) p.down).symm
    · rintro ⟨m, hm, hw⟩
      refine ⟨_, Submodule.mem_map_of_mem hm, ?_⟩
      exact (funext fun p => congrFun hw ⟨p⟩ : _ = _).trans (hright m)
  have hP : ∀ γ : ρ.Slots j (N + a) → k, sumReindex ρ (rfl : N + a = N + a) j *ᵥ
      (rootCoordinates ρ (rfl : N + a = N + a) s r q j *ᵥ γ) = (S *ᵥ γ) ∘ Sum.swap := fun γ => by
    rw [Matrix.mulVec_mulVec]
    funext i
    simp [sumReindex, rootCoordinates, S, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.one_apply]
  refine Submodule.ext fun z => ?_
  obtain ⟨α, γ, rfl⟩ : ∃ α γ, z = Sum.elim α γ := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  simp only [mem_relationComp, mem_splitEquations, mem_ker_fromCols_one, Matrix.one_mulVec,
    graphSumMatrix_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hdot : ∀ (v : ρ.Slots j a → k) (m : ρ.Slots j N → k),
      Sum.elim v (Sum.elim m (v ᵥ* (T * C')) ᵥ* S) ⬝ᵥ Sum.elim α γ =
        v ⬝ᵥ (α + (T * C') *ᵥ ((S *ᵥ γ) ∘ Sum.inr)) + m ⬝ᵥ ((S *ᵥ γ) ∘ Sum.inl) := fun v m => by
    rw [sumElim_dotProduct_sumElim, ← Matrix.dotProduct_mulVec, dotProduct_add,
      Matrix.dotProduct_mulVec v (T * C')]
    conv_lhs => rw [← Sum.elim_comp_inl_inr (S *ᵥ γ), sumElim_dotProduct_sumElim]
    ring
  constructor
  · intro hz
    have hl : (S *ᵥ γ) ∘ Sum.inl ∈ orth (ρ.window N y j) := fun m hm => by
      have h := hz (Sum.elim 0 (Sum.elim m ((0 : ρ.Slots j a → k) ᵥ* (T * C')) ᵥ* S))
        ((key _).2 ⟨m, hm, by simp⟩)
      rw [dotProduct_comm, hdot, zero_dotProduct, zero_add] at h
      rwa [dotProduct_comm]
    have hr : α + (T * C') *ᵥ ((S *ᵥ γ) ∘ Sum.inr) = 0 := dotProduct_eq_zero _ fun v => by
      have h := hz (Sum.elim v (Sum.elim 0 (v ᵥ* (T * C')) ᵥ* S))
        ((key _).2 ⟨0, zero_mem _, by simp⟩)
      rw [dotProduct_comm, hdot, zero_dotProduct, add_zero] at h
      rwa [dotProduct_comm]
    refine ⟨rootCoordinates ρ (rfl : N + a = N + a) s r q j *ᵥ γ,
      ⟨C' *ᵥ ((S *ᵥ γ) ∘ Sum.inr), ?_, ?_, ?_⟩, neg_add_cancel _⟩
    · rw [Matrix.mulVec_mulVec]
      exact hr
    · rw [hP]
      exact neg_add_cancel _
    · rw [hP]
      exact hl
  · rintro ⟨β, ⟨β', h1, h2, h3⟩, h4⟩ x hx
    obtain ⟨m, hm, hxm⟩ := (key x).1 hx
    obtain rfl := neg_add_eq_zero.1 h4
    rw [hP] at h2 h3
    rw [← Sum.elim_comp_inl_inr x, hxm, dotProduct_comm, hdot, ← Matrix.mulVec_mulVec]
    rw [neg_add_eq_zero.1 h2] at h1
    change α + T *ᵥ C' *ᵥ (S *ᵥ γ) ∘ Sum.inr = 0 at h1
    rw [h1, dotProduct_zero, zero_add, dotProduct_comm]
    exact h3 m hm

section Points

variable {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} (hs : IsUnit s') {r q : R'[X]}
  (hq : IsRootMultiplier N a s' r q) (ψ : R' →ₐ[k] k)

/-- The fibre at a rational point of the graphs at coprime roots: a lattice of level `N` and a
jet at the root give a graph. -/
def rootSlice : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a (N + a) :=
  rationalSlice ψ _ ≫ rootGraph ρ (rfl : N + a = N + a) hs hq ≫ prod.fst

/-- It is a closed immersion. -/
theorem isClosedImmersion_rootSlice : IsClosedImmersion (rootSlice ρ hs hq ψ).left := by
  have h1 : rootSlice ρ hs hq ψ ≫ rationalSlice ψ _ =
      rationalSlice ψ _ ≫ rootGraph ρ (rfl : N + a = N + a) hs hq := by
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, rationalSlice, prod.lift_fst, Category.comp_id, rootSlice]
      rfl
    · rw [Category.assoc, Category.assoc, rootGraph_snd, rationalSlice, prod.lift_snd,
        rationalSlice, prod.lift_snd, ← Category.assoc (rootSlice ρ hs hq ψ), comp_toBaseOver]
  have := isClosedImmersion_rootGraph ρ (rfl : N + a = N + a) hs hq
  have := isClosedImmersion_rationalSlice ψ (graphAmbient ρ a (N + a))
  have := isClosedImmersion_rationalSlice ψ
    (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))
  have : IsClosedImmersion ((rootSlice ρ hs hq ψ).left ≫
      (rationalSlice ψ (graphAmbient ρ a (N + a))).left) := by
    rw [← Over.comp_left, h1, Over.comp_left]
    infer_instance
  exact IsClosedImmersion.of_comp (rootSlice ρ hs hq ψ).left
    (rationalSlice ψ (graphAmbient ρ a (N + a))).left

/-- **A twisted graph away from the origin is the sum of a lattice and a jet.** -/
theorem isPointOf_rootSlice {y : LoopGroup k H k} (hy : ρ.IsBounded N y) (j : Fin ρ.count)
    {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k[X]} (hB : scaledFrame N B = ρ.matrix y j)
    {ζ : ArcGroup k H k}
    (hζ : ∀ b c, (X - Polynomial.C (ψ s')) ^ (2 * a) ∣ B b c -
      X ^ N * taylor (-ψ s') (PowerSeries.trunc (2 * a) (ζ.val.ofConv (ρ.coeff j b c))))
    (η : ArcGroup k H k) :
    IsPointOf ((prod.lift (ρ.loopPoint N y) (arcJetPoint (ζ * η) (2 * a)) ≫ rootSlice ρ hs hq ψ) ≫
        graphProj ρ a (N + a) j ≫ graphFactorι k _ _).left
      (orth (twistedGraph ρ a (N + a) N j (ψ s') B η)) := by
  let _ : Algebra R' k := ψ.toRingHom.toAlgebra
  have : IsScalarTower k R' k := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  set z : baseOver k k ⟶ ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) :=
    prod.lift (ρ.loopPoint N y) (arcJetPoint (ζ * η) (2 * a))
  have e1 : z ≫ rationalSlice ψ _ = prod.lift z (baseMap k ψ) := comp_rationalSlice ψ z
  have h := isPointOf_rootGraph ρ (rfl : N + a = N + a) hs hq
    (ArcGroup.jetPoint (ζ * η) (2 * a)) (g := z ≫ rationalSlice ψ _) (x := 𝟙 _)
    (A := k) (M := orth (ρ.window N y j))
    (by rw [e1, prod.lift_snd]; exact Category.id_comp _)
    (by rw [e1, prod.lift_fst_assoc, prod.lift_snd]; exact Category.id_comp _)
    j (by
      rw [e1, prod.lift_fst_assoc, prod.lift_fst_assoc, Category.id_comp]
      exact isPointOf_left_of_eq (loopPoint_factor ρ N y j))
  rw [Category.id_comp] at h
  rw [orth_twistedGraph_eq_rootGraph ρ (hs.map ψ) (hq.map ψ.toRingHom) j hy hB hζ η]
  have e2 : (rootCoordinates ρ (rfl : N + a = N + a) s' r q j).map (algebraMap R' k) =
      rootCoordinates ρ (rfl : N + a = N + a) (ψ s') (r.map ψ.toRingHom) (q.map ψ.toRingHom) j := by
    rw [rootCoordinates, rootCoordinates, slotRootSplit, slotRootSplit, ← Matrix.submatrix_map,
      ← Matrix.submatrix_map, rootSplit_map]
    rfl
  have e3 : (slotTranslation ρ a s' j).map (algebraMap R' k) = slotTranslation ρ a (ψ s') j :=
    slotTranslation_map ρ a ψ.toRingHom s' j
  rw [e2, e3, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h
  simpa only [rootSlice, Category.assoc] using h

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X₀ : Type u}
  [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]

/-- **Away from the origin the twisted graphs are the sums of lattices of loops and jets.** -/
theorem isTwistedLoopGraph_iff_rootSlice (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X₀) (x : baseOver k k ⟶ graphAmbient ρ a (N + a)) :
    IsTwistedLoopGraph ρ a (N + a) N (ψ s') x ↔
      ∃ (g : LoopGroup k H k) (η : ArcGroup k H k), ρ.IsBounded N g ∧
        x = prod.lift (ρ.loopPoint N g) (arcJetPoint η (2 * a)) ≫ rootSlice ρ hs hq ψ := by
  have hc : ψ s' ≠ 0 := (hs.map ψ).ne_zero
  constructor
  · rintro ⟨y, hy, hyN, η, hx⟩
    obtain ⟨ζ, hζ⟩ := exists_arc_frame_dvd ρ hy hc N (2 * a)
    refine ⟨y, ζ * η, hyN, graphAmbient_hom_ext ρ fun j => ?_⟩
    obtain ⟨B, hB, hp⟩ := hx j
    have := isOpenImmersion_graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))
    refine Over.OverMorphism.ext ((cancel_mono (graphFactorι k _ _).left).1 ?_)
    rw [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc]
    exact hp.unique (isPointOf_rootSlice ρ hs hq ψ hyN j hB (hζ j B hB) η)
  · rintro ⟨g, η, hg, rfl⟩
    obtain ⟨y, hy, η₁, rfl⟩ := exists_polynomialLoop_mul_arc hG P g
    have hyN : ρ.IsBounded N y := by simpa using hg.arc_mul_mul_arc 1 η₁⁻¹
    obtain ⟨ζ, hζ⟩ := exists_arc_frame_dvd ρ hy hc N (2 * a)
    refine ⟨y, hy, hyN, ζ⁻¹ * η, fun j => ?_⟩
    obtain ⟨B, _, hB, -, -⟩ := exists_scaledFrame_eq ρ hy hyN j
    refine ⟨B, hB, ?_⟩
    have hp := isPointOf_rootSlice ρ hs hq ψ hyN j hB (hζ j B hB) (ζ⁻¹ * η)
    rw [mul_inv_cancel_left] at hp
    have e : ρ.loopPoint N (y * ArcGroup.toLoopGroup k H k η₁) = ρ.loopPoint N y := by
      refine latticeAmbient_hom_ext ρ fun j => ?_
      refine (loopPoint_factor ρ N _ j).trans (Eq.trans ?_ (loopPoint_factor ρ N y j).symm)
      congr 1
      exact ρ.window_mul_arc N j (fun b c m hm => ((ρ.isBounded_iff N).1 hyN j).1 b c m hm) η₁
    rw [e]
    exact hp

/-- **The fibre of the torsor away from the origin**: the sums of the lattices of level `N` of
loops and all jets. -/
theorem preimage_familyTorsor_root {R : Type u} [CommRing R] [Algebra k R] {s : R}
    (φ : R →ₐ[k] k) (hφ : φ s = ψ s') (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X₀)
    (hclosed : (familyTorsor ρ a (N + a) N s :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left) ∩ closedPoints _ ⊆
      twistedPoints ρ a (N + a) N s) :
    (rationalSlice φ (graphAmbient ρ a (N + a))).left ⁻¹' (familyTorsor ρ a (N + a) N s : Set _) =
      (rootSlice ρ hs hq ψ).left '' ((prod.fst :
          ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _).left ⁻¹'
        closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g})) := by
  have := hG.1
  have := hG.2
  rw [preimage_familyTorsor φ hclosed, hφ]
  set i := (rootSlice ρ hs hq ψ).left
  have : IsClosedImmersion i := isClosedImmersion_rootSlice ρ hs hq ψ
  set L := closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g})
  set E := (prod.fst : ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _).left ⁻¹' L
  have hE : IsClosed E := isClosed_closure.preimage (Scheme.Hom.continuous _)
  have hmem : ∀ (g : LoopGroup k H k) (η : ArcGroup k H k), ρ.IsBounded N g →
      (prod.lift (ρ.loopPoint N g) (arcJetPoint η (2 * a))).left (IsLocalRing.closedPoint k) ∈ E :=
    fun g η hg => by
      refine subset_closure ⟨g, hg, ?_⟩
      change (ρ.loopPoint N g).left (IsLocalRing.closedPoint k) =
        (prod.lift (ρ.loopPoint N g) (arcJetPoint η (2 * a)) ≫ prod.fst).left
          (IsLocalRing.closedPoint k)
      rw [prod.lift_fst]
  refine subset_antisymm (closure_minimal ?_ (i.isClosedEmbedding.isClosedMap _ hE)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, η, hg, rfl⟩ := (isTwistedLoopGraph_iff_rootSlice ρ hs hq ψ hG P x).1 hx
    exact ⟨_, hmem g η hg, rfl⟩
  · refine Set.image_subset_iff.2 ?_
    have := JetAlgebra.smooth k H (2 * a)
    have : Smooth (affineJetScheme k H (2 * a)).hom :=
      (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 (RingHom.smooth_algebraMap.2 inferInstance)
    have := MatrixRealisation.smooth_latticeAmbient (k := k) ρ N
    have := locallyOfFiniteType_prod (ρ.latticeAmbient N k) (affineJetScheme k H (2 * a))
    refine subset_of_forall_point hE (isClosed_closure.preimage i.continuous) fun z hz => ?_
    have := LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient N k).hom
    obtain ⟨g, hg, hgz⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ le_rfl).subset
      (⟨hz, closedPoint_mem_closedPoints (z ≫ prod.fst)⟩ :
        (z ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈ L ∩ closedPoints _)
    obtain ⟨ψ₂, hψ₂⟩ := exists_algHom_of_point (k := k) (A := k) (x := 𝟙 _) (Category.id_comp _)
      (z ≫ prod.snd : baseOver k k ⟶ baseOver k (JetAlgebra k H (2 * a)))
    obtain ⟨η, hη⟩ := ArcGroup.exists_jetPoint_eq ψ₂
    have hz' : z = prod.lift (ρ.loopPoint N g) (arcJetPoint η (2 * a)) := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [prod.lift_fst]
        exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (ρ.latticeAmbient N k).hom
          (by rw [Over.w]; simp) (by rw [Over.w]; simp) hgz.symm)
      · rw [prod.lift_snd]
        refine Over.OverMorphism.ext ?_
        rw [Category.id_comp] at hψ₂
        exact hψ₂.trans (by rw [← hη]; rfl)
    refine subset_closure ⟨_, (isTwistedLoopGraph_iff_rootSlice ρ hs hq ψ hG P _).2
      ⟨g, η, hg, congrArg (· ≫ _) hz'⟩, rfl⟩

end Points

end SatakePackage.LanglandsSatake

end
