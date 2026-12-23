/-
Centred families on retracts of products of Lefschetz algebras.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Blocks
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Restrict
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Summands
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.CentredDecomposition

/-!
# Centred families on retracts of Lefschetz algebras

Finitely many Lefschetz algebras `A w` are modules over a ring `Λ`.  If each has polarised centred
blocks as such a module, as it has when it has a centred decomposition over a span that generates
the image of `Λ` or is a retract of a module with polarised blocks, then on the product of
self-adjoint graded retracts of the `A w` the retracts are refined by a centred family with
symmetric centres.

## Main definitions and results

* `QuantumGroup.PositivityRoute.lefschetzWeights`,
  `QuantumGroup.PositivityRoute.hasPolarizedBlocks_of_centredDecomposition`
* `QuantumGroup.PositivityRoute.algebraWeights`, `QuantumGroup.PositivityRoute.retractWeights`
* `QuantumGroup.PositivityRoute.retractMul`, `QuantumGroup.PositivityRoute.retractFactor`
* `QuantumGroup.PositivityRoute.exists_family_retract`
-/

open Finset Module HodgeRiemann

namespace QuantumGroup.PositivityRoute

variable {W : Type} {A : W → Type} [∀ w, CommRing (A w)] [∀ w, Algebra ℝ (A w)]
  (L : ∀ w, LefschetzAlgebra (A w)) {Λ : Type*} [CommRing Λ] [Algebra ℝ Λ] (ψ : ∀ w, Λ →ₐ[ℝ] A w)
  (p : ∀ w, End ℝ (A w))

/-- The weights of an algebra: twice the degree less the socle degree. -/
def lefschetzWeights {B : Type} [CommRing B] [Algebra ℝ B] (M : LefschetzAlgebra B) (y : ℤ) :
    Submodule ℝ B :=
  ⨆ (n : ℕ) (_ : 2 * (n : ℤ) - M.dim = y), M.gr n

theorem exists_mem_gr_of_mem_lefschetzWeights {B : Type} [CommRing B] [Algebra ℝ B]
    {M : LefschetzAlgebra B} {y : ℤ} {x : B} (hx : x ∈ lefschetzWeights M y) :
    x = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) - M.dim = y ∧ x ∈ M.gr n := by
  by_cases h : ∃ n : ℕ, 2 * (n : ℤ) - M.dim = y
  · obtain ⟨n, hn⟩ := h
    refine Or.inr ⟨n, hn, ?_⟩
    refine (iSup₂_le fun m hm => ?_ :
      (⨆ (m : ℕ) (_ : 2 * (m : ℤ) - M.dim = y), M.gr m) ≤ M.gr n) hx
    rw [show m = n by omega]
  · push Not at h
    have := (iSup₂_le fun m hm => absurd hm (h m) :
      (⨆ (m : ℕ) (_ : 2 * (m : ℤ) - M.dim = y), M.gr m) ≤ (⊥ : Submodule ℝ B)) hx
    exact Or.inl (by simpa using this)

/-- The weights of the product: twice the degree less the socle degree. -/
def algebraWeights (y : ℤ) : Submodule ℝ (∀ w, A w) :=
  Submodule.pi Set.univ fun w => lefschetzWeights (L w) y

theorem mem_algebraWeights_of_mem {y : ℤ} {x : ∀ w, A w}
    (h : ∀ w, ∃ n : ℕ, 2 * (n : ℤ) - (L w).dim = y ∧ x w ∈ (L w).gr n ∨ x w = 0) :
    x ∈ algebraWeights L y := fun w _ => by
  obtain ⟨n, ⟨hn, hx⟩ | hx⟩ := h w
  · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn hx)
  · simp [hx]

theorem exists_mem_gr_of_mem_algebraWeights {y : ℤ} {x : ∀ w, A w} (hx : x ∈ algebraWeights L y)
    (w : W) : x w = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) - (L w).dim = y ∧ x w ∈ (L w).gr n :=
  exists_mem_gr_of_mem_lefschetzWeights (hx w trivial)

/-- The product of the retracts. -/
abbrev Retract : Type := ∀ w, LinearMap.range (p w)

/-- The weights of the product of the retracts. -/
def retractWeights (y : ℤ) : Submodule ℝ (Retract p) :=
  (algebraWeights L y).comap (LinearMap.pi fun w =>
    (LinearMap.range (p w)).subtype ∘ₗ LinearMap.proj w)

theorem mem_retractWeights_iff {y : ℤ} {q : Retract p} :
    q ∈ retractWeights L p y ↔ ∀ w, ((q w : LinearMap.range (p w)) : A w) = 0 ∨
      ∃ n : ℕ, 2 * (n : ℤ) - (L w).dim = y ∧ ((q w : LinearMap.range (p w)) : A w) ∈ (L w).gr n :=
  ⟨fun h w => exists_mem_gr_of_mem_algebraWeights L h w, fun h =>
    mem_algebraWeights_of_mem L fun w => (h w).elim (fun h0 => ⟨0, Or.inr h0⟩)
      fun ⟨n, hn⟩ => ⟨n, Or.inl hn⟩⟩

/-- The action of `Λ` on the product of the retracts. -/
noncomputable def retractMul (q : Λ) : End ℝ (Retract p) :=
  LinearMap.pi fun w => (p w).rangeRestrict ∘ₗ LinearMap.mulLeft ℝ (ψ w q) ∘ₗ
    (LinearMap.range (p w)).subtype ∘ₗ LinearMap.proj w

theorem coe_retractMul (hp : ∀ w x, p w (p w x) = p w x)
    (hpψ : ∀ w q x, p w (ψ w q * x) = ψ w q * p w x) (q : Λ) (x : Retract p) (w : W) :
    ((retractMul ψ p q x w : LinearMap.range (p w)) : A w) = ψ w q * x w := by
  obtain ⟨a, ha⟩ := (x w).2
  change p w (ψ w q * (x w : A w)) = _
  rw [hpψ, ← ha, hp]

/-- The projections onto the pieces of a centred decomposition keep the degrees. -/
theorem exists_pieceProjections {B : Type} [CommRing B] [Algebra ℝ B] {M : LefschetzAlgebra B}
    {F : Submodule ℝ B} {c : B} (dec : CentredDecomposition M F c) :
    ∃ π : StringIndex M.dim → End ℝ B,
      (∀ k x, π k x ∈ dec.piece k) ∧ (∀ k, ∀ x ∈ dec.piece k, π k x = x) ∧
      (∀ k l, k ≠ l → ∀ x ∈ dec.piece l, π k x = 0) ∧ (∀ x, ∑ k, π k x = x) ∧
      ∀ k n, ∀ x ∈ M.gr n, π k x ∈ M.gr n := by
  classical
  let := M.graded
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap dec.piece) dec.isInternal
  let π : StringIndex M.dim → End ℝ B := fun k => (DirectSum.coeLinearMap dec.piece) ∘ₗ
    (DirectSum.lof ℝ _ (fun k => dec.piece k) k) ∘ₗ
    (DirectSum.component ℝ _ (fun k => dec.piece k) k) ∘ₗ e.symm.toLinearMap
  have hmem : ∀ k x, π k x ∈ dec.piece k := fun k x => by simp [π, DirectSum.coeLinearMap_lof]
  have hsymm : ∀ l (x : B) (hx : x ∈ dec.piece l),
      e.symm x = DirectSum.lof ℝ _ (fun k => dec.piece k) l ⟨x, hx⟩ := fun l x hx => by
    rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
    exact (DirectSum.coeLinearMap_of dec.piece l ⟨x, hx⟩).symm
  have hid : ∀ k, ∀ x ∈ dec.piece k, π k x = x := fun k x hx => by
    simp [π, hsymm k x hx, DirectSum.coeLinearMap_lof]
  have hne : ∀ k l, k ≠ l → ∀ x ∈ dec.piece l, π k x = 0 := fun k l hkl x hx => by
    simp [π, hsymm l x hx, DirectSum.component.of, Ne.symm hkl]
  have hsum : ∀ x, ∑ k, π k x = x := fun x => by
    conv_rhs => rw [← e.apply_symm_apply x]
    conv_rhs => rw [← DirectSum.sum_univ_of (e.symm x)]
    rw [map_sum]
    rfl
  refine ⟨π, hmem, hid, hne, hsum, fun k n x hx => ?_⟩
  have hterm : ∀ l, (DirectSum.decompose M.gr (π l x) n : B) ∈ dec.piece l := by
    intro l
    refine Submodule.iSup_induction _ (dec.homogeneous l (hmem l x))
      (motive := fun a => (DirectSum.decompose M.gr a n : B) ∈ dec.piece l)
      (fun m a ha => ?_) (by simp) fun a b ha hb => by simpa using add_mem ha hb
    by_cases hmn : m = n
    · subst hmn
      rw [DirectSum.decompose_of_mem_same _ ha.2]
      exact ha.1
    · rw [DirectSum.decompose_of_mem_ne _ ha.2 hmn]
      exact zero_mem _
  have hdec : x = ∑ l, (DirectSum.decompose M.gr (π l x) n : B) := by
    conv_lhs => rw [← DirectSum.decompose_of_mem_same _ hx, ← hsum x]
    simp [DirectSum.decompose_sum]
  rw [hdec, map_sum, sum_eq_single k (fun l _ hlk => hne k l (Ne.symm hlk) _ (hterm l))
    (fun hk => absurd (mem_univ k) hk), hid k _ (hterm k)]
  exact SetLike.coe_mem _

/-- The algebra generated by the span keeps the pieces and is self-adjoint for their forms. -/
theorem mul_mem_piece_and_form_mul {B : Type} [CommRing B] [Algebra ℝ B] {M : LefschetzAlgebra B}
    {F : Submodule ℝ B} {c : B} (dec : CentredDecomposition M F c) {q : B}
    (hq : q ∈ Algebra.adjoin ℝ (F : Set B)) (k : StringIndex M.dim) :
    (∀ x ∈ dec.piece k, q * x ∈ dec.piece k) ∧
      ∀ x ∈ dec.piece k, ∀ y ∈ dec.piece k, dec.form k (q * x) y = dec.form k x (q * y) := by
  induction hq using Algebra.adjoin_induction with
  | mem f hf => exact ⟨dec.mul_mem k f hf, dec.form_mul k f hf⟩
  | algebraMap r =>
    exact ⟨fun x hx => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hx,
      fun x _ y _ => by simp [← Algebra.smul_def]⟩
  | add a b _ _ ha hb =>
    exact ⟨fun x hx => by rw [add_mul]; exact add_mem (ha.1 x hx) (hb.1 x hx),
      fun x hx y hy => by simp [add_mul, ha.2 x hx y hy, hb.2 x hx y hy]⟩
  | mul a b _ _ ha hb =>
    exact ⟨fun x hx => by rw [mul_assoc]; exact ha.1 _ (hb.1 x hx), fun x hx y hy => by
      rw [mul_assoc, ha.2 _ (hb.1 x hx) y hy, hb.2 x hx _ (ha.1 y hy), mul_left_comm b a,
        mul_assoc]⟩

/-- A centred decomposition over a span that generates the image of `Λ` gives polarised blocks. -/
theorem hasPolarizedBlocks_of_centredDecomposition {B : Type} [CommRing B] [Algebra ℝ B]
    {M : LefschetzAlgebra B} {F : Submodule ℝ B} {c : B} (dec : CentredDecomposition M F c)
    (hc : c ∈ M.gr 1) (ψ : Λ →ₐ[ℝ] B) (hψF : ∀ q, ψ q ∈ Algebra.adjoin ℝ (F : Set B)) {q₀ : Λ}
    (hq₀ : ψ q₀ = c) :
    HasPolarizedBlocks (fun q => LinearMap.mulLeft ℝ (ψ q)) q₀ (lefschetzWeights M) := by
  obtain ⟨π, hπmem, hπid, hπne, hπsum, hπhom⟩ := exists_pieceProjections dec
  have hmul := fun k q => mul_mem_piece_and_form_mul dec (hψF q) k
  have hTpow : ∀ (k : ℕ) (x : B), (LinearMap.mulLeft ℝ (ψ q₀) ^ k) x = c ^ k * x := fun k x => by
    rw [LinearMap.pow_mulLeft, hq₀]
    rfl
  have hnp : ∀ {k y x}, x ∈ lefschetzWeights M y → π k x = x → x ≠ 0 →
      ∃ n : ℕ, 2 * (n : ℤ) - M.dim = y ∧ x ∈ dec.piece k ⊓ M.gr n := by
    intro k y x hx hπx hne
    obtain ⟨n, hn, hgr⟩ := (exists_mem_gr_of_mem_lefschetzWeights hx).resolve_left hne
    exact ⟨n, hn, hπx ▸ hπmem k x, hgr⟩
  refine ⟨StringIndex M.dim, inferInstance, π, StringIndex.centre, dec.form,
    ⟨⟨fun k => LinearMap.ext fun x => hπid k _ (hπmem k x),
      fun k l hkl => LinearMap.ext fun x => hπne k l hkl _ (hπmem l x)⟩,
      LinearMap.ext fun x => by simpa using hπsum x⟩,
    fun k => ⟨fun q x => ?_, fun y x hx => ?_⟩,
    fun k => ⟨fun y x hx => ?_, fun i x hx hπx h0 => ?_, fun i y hy hπy => ?_,
      fun x y _ _ => dec.form_symm k x y, fun q x y hx hy => ?_,
      fun a b hab x hx x' hx' hπx hπx' => ?_, fun i x hx hπx hprim h0 => ?_⟩⟩
  · simp only [LinearMap.mulLeft_apply]
    conv_lhs => rw [← hπsum x, mul_sum, map_sum]
    rw [sum_eq_single k
      (fun l _ hl => hπne _ l (Ne.symm hl) _ ((hmul l q).1 _ (hπmem l x)))
      (fun h => absurd (mem_univ _) h), hπid _ _ ((hmul k q).1 _ (hπmem k x))]
  · rw [add_zero]
    rcases exists_mem_gr_of_mem_lefschetzWeights hx with h0 | ⟨n, hn, hgr⟩
    · simp [h0]
    · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn (hπhom _ _ _ hgr))
  · rcases exists_mem_gr_of_mem_lefschetzWeights hx with h0 | ⟨n, hn, hgr⟩
    · simp [h0]
    · exact Submodule.mem_iSup_of_mem (1 + n) (Submodule.mem_iSup_of_mem (by push_cast; omega)
        (by simpa [hq₀] using M.mul_mem hc hgr))
  · by_contra hne
    obtain ⟨n, hn, hmem⟩ := hnp hx hπx hne
    exact hne ((dec.bijOn k n i (by omega)).injOn hmem (zero_mem _ : (0 : B) ∈ dec.piece k ⊓ M.gr n)
      (by simpa [← hq₀, hTpow] using h0))
  · by_cases hy0 : y = 0
    · exact ⟨0, zero_mem _, map_zero _, by simp [hy0]⟩
    obtain ⟨n, hn, hmem⟩ := hnp hy hπy hy0
    obtain ⟨m, rfl⟩ : ∃ m, n = i + m := by
      refine Nat.exists_eq_add_of_le (not_lt.1 fun hlt => hy0 ?_)
      rwa [dec.eq_bot_of_lt k n (by omega), Submodule.mem_bot] at hmem
    obtain ⟨x, hx, hxy⟩ := (dec.bijOn k m i (by push_cast at hn; omega)).surjOn hmem
    exact ⟨x, Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem (by push_cast at hn ⊢; omega) hx.2), hπid k x hx.1,
      (hTpow i x).trans hxy⟩
  · exact (hmul k q).2 _ (hx ▸ hπmem k x) _ (hy ▸ hπmem k y)
  · by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hx'0 : x' = 0
    · simp [hx'0]
    obtain ⟨n, hn, hmem⟩ := hnp hx hπx hx0
    obtain ⟨n', hn', hmem'⟩ := hnp hx' hπx' hx'0
    exact dec.form_eq_zero k n n' (by omega) _ hmem _ hmem'
  · by_contra hne
    obtain ⟨n, hn, hmem⟩ := hnp hx hπx hne
    have := dec.form_pos k n i (by omega) _ hmem hne (by simpa [← hq₀, hTpow] using hprim)
    rw [dec.form_symm, ← hTpow i x, h0] at this
    simp at this

variable [DecidableEq W]

/-- The projection onto one factor. -/
noncomputable def retractFactor (w : W) : End ℝ (Retract p) :=
  LinearMap.single ℝ (fun w => LinearMap.range (p w)) w ∘ₗ LinearMap.proj w

variable [Fintype W]

/-- The retracts are refined by a centred family with symmetric centres. -/
theorem exists_family_retract {q₀ : Λ}
    (hgood : ∀ w, HasPolarizedBlocks (fun q => LinearMap.mulLeft ℝ (ψ w q)) q₀
      (lefschetzWeights (L w)))
    (hp : ∀ w x, p w (p w x) = p w x) (hpgr : ∀ w n, ∀ x ∈ (L w).gr n, p w x ∈ (L w).gr n)
    (hpψ : ∀ w q x, p w (ψ w q * x) = ψ w q * p w x)
    (hpdeg : ∀ w x y, (L w).deg (p w x * y) = (L w).deg (x * p w y)) :
    ∃ (κ : Type) (_ : Fintype κ) (pk : κ → W) (z : κ → ℤ) (g : κ → commutant (retractMul ψ p)),
      IsCentredFamily (commutantDegree (retractMul ψ p) (retractWeights L p)) g z ∧
        CompleteOrthogonalIdempotents g ∧ (∀ k, g k ≠ 0) ∧
        (∀ w, ((∑ k with pk k = w, g k : commutant (retractMul ψ p)) : End ℝ (Retract p)) =
          retractFactor p w) ∧
        HasSymmetricCentres (commutantDegree (retractMul ψ p) (retractWeights L p)) g z pk := by
  classical
  have := fun w => (L w).finite
  let := fun w => (L w).graded
  let T : Λ → End ℝ (∀ w, A w) := fun q => LinearMap.mulLeft ℝ fun w => ψ w q
  let G := algebraWeights L
  obtain ⟨J, _, π, z, B, hπc, hπ0, hB⟩ : HasPolarizedBlocks T q₀ G := HasPolarizedBlocks.pi hgood
  let P : (∀ w, A w) →ₗ[ℝ] (∀ w, A w) →ₗ[ℝ] ℝ :=
    ∑ w, ((LinearMap.mul ℝ (A w)).compr₂ (L w).deg).compl₁₂ (LinearMap.proj w) (LinearMap.proj w)
  have hPapp : ∀ x y, P x y = ∑ w, (L w).deg (x w * y w) := fun x y => by simp [P]
  have hd : IsSelfDual T G P := by
    refine ⟨eq_top_iff.2 fun x _ => ?_, ⟨univ.sup fun w => (L w).dim, fun y hy => ?_⟩,
      fun x y => by simp [hPapp, mul_comm], fun x hx => funext fun w => ?_,
      fun q x y => by simp [hPapp, T, mul_comm, mul_left_comm], fun a b hab x hx y hy => ?_⟩
    · rw [← Finset.univ_sum_single x]
      refine sum_mem fun w _ => ?_
      rw [← DirectSum.sum_support_decompose (L w).gr (x w), ← LinearMap.coe_single ℝ A,
        map_sum]
      refine sum_mem fun n _ => Submodule.mem_iSup_of_mem (2 * (n : ℤ) - (L w).dim)
        (mem_algebraWeights_of_mem L fun v => ?_)
      by_cases hv : v = w
      · subst hv
        exact ⟨n, Or.inl ⟨rfl, by simp⟩⟩
      · exact ⟨0, Or.inr (by simp [Pi.single_eq_of_ne hv])⟩
    · rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      funext w
      rcases exists_mem_gr_of_mem_algebraWeights L hx w with h0 | ⟨n, hn, hgr⟩
      · exact h0
      · refine (L w).eq_zero_of_dim_lt hgr ?_
        have : (L w).dim ≤ univ.sup fun w => (L w).dim :=
          le_sup (f := fun w => (L w).dim) (mem_univ w)
        have := abs_le.not.1 (not_le.2 hy)
        omega
    · refine (L w).perfect _ fun b => ?_
      have := hx (Pi.single w b)
      rw [hPapp, sum_eq_single w (fun v _ hv => by simp [Pi.single_eq_of_ne hv]) (by simp),
        Pi.single_eq_same] at this
      exact this
    · rw [hPapp]
      refine sum_eq_zero fun w _ => ?_
      rcases exists_mem_gr_of_mem_algebraWeights L hx w with h0 | ⟨n, hn, hgr⟩
      · simp [h0]
      rcases exists_mem_gr_of_mem_algebraWeights L hy w with h0 | ⟨m, hm, hgr'⟩
      · simp [h0]
      exact (L w).deg_mul_eq_zero hgr hgr' (by omega)
  let i : Retract p →ₗ[ℝ] ∀ w, A w :=
    LinearMap.pi fun w => (LinearMap.range (p w)).subtype ∘ₗ LinearMap.proj w
  let r : (∀ w, A w) →ₗ[ℝ] Retract p := LinearMap.pi
      fun w => (p w).rangeRestrict ∘ₗ LinearMap.proj w
  have hri : ∀ x, r (i x) = x := fun x => funext fun w => Subtype.ext <| by
    obtain ⟨b, hb⟩ := (x w).2
    change p w (x w : A w) = x w
    rw [← hb, hp]
  let ω : Option W → End ℝ (∀ w, A w) := fun o => o.elim (1 - i ∘ₗ r)
    fun w => LinearMap.single ℝ A w ∘ₗ p w ∘ₗ LinearMap.proj w
  have hωsome : ∀ w x, ω (some w) x = Pi.single w (p w (x w)) := fun _ _ => rfl
  have hωnone : ∀ x w, ω none x w = x w - p w (x w) := fun _ _ => rfl
  have hω : CompleteOrthogonalIdempotents ω := by
    refine ⟨⟨fun o => LinearMap.ext fun x => funext fun v => ?_,
      fun o o' hoo => LinearMap.ext fun x => funext fun v => ?_⟩,
      LinearMap.ext fun x => funext fun v => ?_⟩
    · cases o with
      | none => simp [hωnone, hp]
      | some w =>
        by_cases hv : v = w
        · subst hv; simp [hωsome, hp]
        · simp [hωsome, Pi.single_eq_of_ne hv]
    · rcases o with _ | w <;> rcases o' with _ | w'
      · exact absurd rfl hoo
      · by_cases hv : v = w'
        · subst hv; simp [hωsome, hωnone, hp]
        · simp [hωsome, hωnone, Pi.single_eq_of_ne hv]
      · by_cases hv : v = w
        · subst hv; simp [hωsome, hωnone, hp]
        · simp [hωsome, Pi.single_eq_of_ne hv]
      · have hww : w ≠ w' := fun h => hoo (by rw [h])
        by_cases hv : v = w
        · subst hv; simp [hωsome, Pi.single_eq_of_ne hww]
        · simp [hωsome, Pi.single_eq_of_ne hv]
    · simp [Fintype.sum_option, hωnone, hωsome, Finset.sum_apply]
  have hω0 : ∀ o, ω o ∈ degreeMaps T G 0 := by
    intro o
    refine ⟨fun q x => funext fun v => ?_, fun y x hx => ?_⟩
    · cases o with
      | none => simp [hωnone, T, hpψ, mul_sub]
      | some w =>
        by_cases hv : v = w
        · subst hv; simp [hωsome, T, hpψ]
        · simp [hωsome, T, Pi.single_eq_of_ne hv]
    · rw [add_zero]
      refine mem_algebraWeights_of_mem L fun v => ?_
      rcases exists_mem_gr_of_mem_algebraWeights L hx v with h0 | ⟨n, hn, hgr⟩
      · refine ⟨0, Or.inr ?_⟩
        cases o with
        | none => simp [hωnone, h0]
        | some w =>
          by_cases hv : v = w
          · subst hv; simp [hωsome, h0]
          · simp [hωsome, Pi.single_eq_of_ne hv]
      · refine ⟨n, Or.inl ⟨hn, ?_⟩⟩
        cases o with
        | none => rw [hωnone]; exact sub_mem hgr (hpgr v n _ hgr)
        | some w =>
          by_cases hv : v = w
          · subst hv; simpa [hωsome] using hpgr v n _ hgr
          · simp [hωsome, Pi.single_eq_of_ne hv]
  have hωP : ∀ o x y, P (ω o x) y = P x (ω o y) := by
    intro o x y
    rw [hPapp, hPapp]
    refine sum_congr rfl fun v _ => ?_
    cases o with
    | none => simp [hωnone, sub_mul, mul_sub, hpdeg]
    | some w =>
      by_cases hv : v = w
      · subst hv; simp [hωsome, hpdeg]
      · simp [hωsome, Pi.single_eq_of_ne hv]
  obtain ⟨κ, _, pk, zk, g, hg, hgc, hgne, hgs, hgsym⟩ :=
    exists_symmetric_family π z B hπc hπ0 hB hd ω hω hω0 hωP
  have hcut : i ∘ₗ r = ∑ w, ∑ k with pk k = some w, g k := by
    refine LinearMap.ext fun x => funext fun v => ?_
    simp only [hgs, LinearMap.sum_apply, Finset.sum_apply, hωsome, Finset.sum_pi_single,
      mem_univ, if_true]
    rfl
  have hiT : ∀ q x, i (retractMul ψ p q x) = T q (i x) := fun q x => funext fun w =>
    coe_retractMul ψ p hp hpψ q x w
  have hrT : ∀ q v, r (T q v) = retractMul ψ p q (r v) := fun q v => funext fun w =>
    Subtype.ext ((hpψ w q (v w)).trans (coe_retractMul ψ p hp hpψ q (r v) w).symm)
  have hrG : ∀ y, ∀ v ∈ G y, r v ∈ retractWeights L p y := fun y v hv => by
    change i (r v) ∈ G y
    rw [← LinearMap.comp_apply, hcut, LinearMap.sum_apply]
    exact sum_mem fun w _ => by rw [hgs]; simpa using (hω0 (some w)).2 y v hv
  obtain ⟨κ', _, pk', z', g', hg', hgc', hgne', hgs', hgsym'⟩ :=
    hg.exists_restrict hgc hgne pk hgsym i r hri hiT hrT (fun _ _ hx => hx) hrG hcut
  refine ⟨κ', inferInstance, pk', z', g', hg', hgc', hgne', fun w =>
    LinearMap.ext fun q => ?_, hgsym'⟩
  have h1 := congrArg r (hgs' w (i q))
  rw [hri, hri, hgs] at h1
  refine h1.trans (funext fun v => Subtype.ext ?_)
  change p v (ω (some w) (i q) v) = _
  obtain ⟨b, hb⟩ := (q v).2
  by_cases hv : v = w
  · subst hv
    simp [hωsome, retractFactor, i, ← hb, hp]
  · simp [hωsome, retractFactor, Pi.single_eq_of_ne hv]

end QuantumGroup.PositivityRoute
