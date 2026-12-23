import Canon.Lemmas.Soergel.Yified.YMaps
import Canon.Lemmas.Soergel.NullHom

/-!
# Obstruction theory for curved differentials linear over the variables `y`

Between bounded complexes all of whose chain maps of negative homological degree are
null-homotopic, a chain map of curved differentials `d + O(y)` of equal curvature whose degree in
`y` is large enough is null-homotopic. So homotopy equivalences lift to the curved differentials,
and the lifts are unique up to homotopy.

## Main definitions

* `Soergel.BimoduleComplex.IsYLift`: a differential `d + O(y)` of given curvature.
* `Soergel.BimoduleComplex.NegHomTrivial`: the vanishing that the obstruction theory needs.

## Main results

* `Soergel.BimoduleComplex.exists_null`: null homotopies.
* `Soergel.BimoduleComplex.exists_yHtpyEquiv`: lifts of homotopy equivalences.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} (S : Finset (Fin n))
  {M N P : BimoduleComplex k n}

/-- The componentwise composite of two pairs. -/
abbrev yComp (y : YPair S ι N P) (x : YPair S ι M N) : YPair S ι M P :=
  (y.1 ∘ₗ x.1, y.2 ∘ₗ x.2)

/-- The identity pair. -/
abbrev yId (ι : Type) (M : BimoduleComplex k n) : YPair S ι M M :=
  (LinearMap.id, LinearMap.id)

/-- The curvature `∑ i, y (lab i) (x i - x' (σ i))`. -/
def yCurvature (lab : Fin n → ι) (σ : Equiv.Perm (Fin n)) (M : BimoduleComplex k n) :
    Module.End k (MvPolynomial ι k ⊗[k] M.carrier) :=
  ∑ i, coeffMulX M.carrier (lab i) * scalarEnd ι (M.xl i - M.xr (σ i))

/-- A differential `d + O(y)` of curvature `∑ i, y (lab i) (x i - x' (σ i))`. -/
structure IsYLift (lab : Fin n → ι) (σ : Equiv.Perm (Fin n)) (D : YPair S ι M M) : Prop where
  mem : D ∈ yMaps S ι M M 0 1 0
  coeff_zero : yCoeff 0 D.1 = M.d
  curvature : D.1 * D.1 = yCurvature lab σ M

/-- All chain maps of negative homological degree are null-homotopic. -/
def NegHomTrivial (M N : BimoduleComplex k n) : Prop :=
  ∀ p q : ℤ, q < 0 → NullHom M N p q

variable {S} {p q : ℤ} {r : ℕ} {lab : Fin n → ι} {σ : Equiv.Perm (Fin n)}

theorem yId_mem : yId S ι M ∈ yMaps S ι M M 0 0 0 := by
  have h := yPair_mem_yMaps (S := S) (ι := ι) (α := 0) (p := 0) (q := 0)
    (f := ⟨LinearMap.id, (IsBimodHom.id M).mem_biHom⟩)
    ((IsBimodHom.id M).congr_deg (by simp) (by simp)) le_rfl
  have he : yId S ι M = yPair S (0 : ι →₀ ℕ) ⟨LinearMap.id, (IsBimodHom.id M).mem_biHom⟩ := by
    rw [yPair_apply, hochschildHom_id, yTerm_zero_left, yTerm_zero_left, LinearMap.lTensor_id,
      LinearMap.lTensor_id]
  rw [he]
  simpa using h

theorem yMaps_comp_curvature {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    x.1 ∘ₗ yCurvature lab σ M = yCurvature lab σ N ∘ₗ x.1 := by
  refine LinearMap.ext fun t => ?_
  simp only [yCurvature, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine LinearMap.congr_fun (?_ : x.1 ∘ₗ (coeffMulX M.carrier (lab i) *
    scalarEnd ι (M.xl i - M.xr (σ i))) = (coeffMulX N.carrier (lab i) *
    scalarEnd ι (N.xl i - N.xr (σ i))) ∘ₗ x.1) t
  simp only [Module.End.mul_eq_comp]
  rw [← LinearMap.comp_assoc, (yMaps_commute_coeffMulX hx _).1, LinearMap.comp_assoc,
    yMaps_fst_natural hx (M.xl i - M.xr (σ i)) (N.xl i - N.xr (σ i))
      (fun f => LinearMap.ext fun m => by simp [f.2.1, f.2.2]),
    LinearMap.comp_assoc]

/-- The boundary `E H + (-1)^q H D` of a pair `H`. -/
def yBoundary (D : YPair S ι M M) (E : YPair S ι N N) (q : ℤ) :
    YPair S ι M N →ₗ[k] YPair S ι M N where
  toFun H := yComp S E H + ((q.negOnePow : ℤ) : k) • yComp S H D
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;>
    simp only [yComp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      LinearMap.comp_add, LinearMap.add_comp, smul_add] <;> abel
  map_smul' c x := by
    refine Prod.ext ?_ ?_ <;>
    simp only [yComp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      LinearMap.comp_smul, LinearMap.smul_comp, smul_add, RingHom.id_apply, smul_comm c]

theorem yBoundary_fst (D : YPair S ι M M) (E : YPair S ι N N) (q : ℤ) (H : YPair S ι M N) :
    (yBoundary D E q H).1 = E.1 ∘ₗ H.1 + ((q.negOnePow : ℤ) : k) • (H.1 ∘ₗ D.1) :=
  rfl

theorem yBoundary_snd (D : YPair S ι M M) (E : YPair S ι N N) (q : ℤ) (H : YPair S ι M N) :
    (yBoundary D E q H).2 = E.2 ∘ₗ H.2 + ((q.negOnePow : ℤ) : k) • (H.2 ∘ₗ D.2) :=
  rfl

theorem yBoundary_one (D : YPair S ι M M) (E : YPair S ι N N) (H : YPair S ι M N) :
    yBoundary D E 1 H = yComp S E H - yComp S H D := by
  refine Prod.ext (LinearMap.ext fun t => ?_) (LinearMap.ext fun t => ?_) <;>
  simp [yBoundary_fst, yBoundary_snd, sub_eq_add_neg]

theorem yBoundary_zero (D : YPair S ι M M) (E : YPair S ι N N) (H : YPair S ι M N) :
    yBoundary D E 0 H = yComp S E H + yComp S H D := by
  refine Prod.ext (LinearMap.ext fun t => ?_) (LinearMap.ext fun t => ?_) <;>
  simp [yBoundary_fst, yBoundary_snd]

theorem yBoundary_mem {D : YPair S ι M M} {E : YPair S ι N N} (hD : IsYLift S lab σ D)
    (hE : IsYLift S lab σ E) {H : YPair S ι M N} (hH : H ∈ yMaps S ι M N p (q - 1) r) (s : ℤ) :
    yBoundary D E s H ∈ yMaps S ι M N p q r := by
  refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
  · simpa using yMaps_comp hE.mem hH
  · simpa using yMaps_comp hH hD.mem

theorem yBoundary_anticomm {D : YPair S ι M M} {E : YPair S ι N N} (hD : IsYLift S lab σ D)
    (hE : IsYLift S lab σ E) {H : YPair S ι M N} (hH : H ∈ yMaps S ι M N p (q - 1) r) :
    E.1 ∘ₗ (yBoundary D E q H).1 =
      ((q.negOnePow : ℤ) : k) • ((yBoundary D E q H).1 ∘ₗ D.1) := by
  have h : E.1 ∘ₗ (E.1 ∘ₗ H.1) = (H.1 ∘ₗ D.1) ∘ₗ D.1 := by
    rw [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp E.1 E.1, hE.curvature,
      LinearMap.comp_assoc, ← Module.End.mul_eq_comp D.1 D.1, hD.curvature,
      yMaps_comp_curvature hH]
  simp only [yBoundary_fst, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.add_comp,
    LinearMap.smul_comp, smul_add, smul_smul, negOnePow_mul_self, one_smul, h,
    LinearMap.comp_assoc]
  abel

section

variable [Fintype ι] [DecidableEq ι]

/-- The difference of a differential `d + O(y)` and of `d` has positive degree in `y`. -/
theorem IsYLift.sub_mem_one {D : YPair S ι M M} (hD : IsYLift S lab σ D) :
    D - yPair S 0 ⟨M.d, (IsBimodHom.d M).mem_biHom⟩ ∈ yMaps S ι M M 0 1 1 := by
  refine mem_yMaps_succ (sub_mem hD.mem
    (yPair_mem_yMaps ((IsBimodHom.d M).congr_deg (by simp) (by simp)) le_rfl)) fun α hα => ?_
  rw [(Finsupp.degree_eq_zero_iff α).mp hα, Prod.fst_sub, map_sub, yPair_apply, yCoeff_yTerm,
    if_pos rfl, hD.coeff_zero, sub_self]

theorem yCoeff_comp_left {E : YPair S ι N N} (hE : IsYLift S lab σ E) {x : YPair S ι M N}
    (hx : x ∈ yMaps S ι M N p q r) {α : ι →₀ ℕ} (hα : α.degree = r) :
    yCoeff α (E.1 ∘ₗ x.1) = N.d ∘ₗ yCoeff α x.1 := by
  have h := yCoeff_eq_zero (yMaps_comp hE.sub_mem_one hx) (α := α) (by omega)
  rw [Prod.fst_sub, LinearMap.sub_comp, map_sub, sub_eq_zero] at h
  rw [h, yPair_apply, yTerm_zero_left, yCoeff_lTensor_comp]

theorem yCoeff_comp_right {D : YPair S ι M M} (hD : IsYLift S lab σ D) {x : YPair S ι M N}
    (hx : x ∈ yMaps S ι M N p q r) {α : ι →₀ ℕ} (hα : α.degree = r) :
    yCoeff α (x.1 ∘ₗ D.1) = yCoeff α x.1 ∘ₗ M.d := by
  have h := yCoeff_eq_zero (yMaps_comp hx hD.sub_mem_one) (α := α) (by omega)
  rw [Prod.fst_sub, LinearMap.comp_sub, map_sub, sub_eq_zero] at h
  rw [h, yPair_apply, yTerm_zero_left, yCoeff_comp_lTensor]

/-- A chain map of curved differentials whose homological degree, less twice its degree in `y`,
is negative is null-homotopic. -/
theorem exists_null (hM : IsHomBounded M) (hN : IsHomBounded N) (hnull : NegHomTrivial M N)
    {D : YPair S ι M M} {E : YPair S ι N N} (hD : IsYLift S lab σ D) (hE : IsYLift S lab σ E)
    {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) (hq : q - 2 * r < 0)
    (hc : E.1 ∘ₗ x.1 = ((q.negOnePow : ℤ) : k) • (x.1 ∘ₗ D.1)) :
    ∃ H ∈ yMaps S ι M N p (q - 1) r, x = yBoundary D E q H := by
  obtain ⟨R, hR⟩ := exists_yMaps_eq_bot (S := S) (ι := ι) hM hN q
  induction hj : R - r generalizing r x with
  | zero =>
    rw [hR p r (by omega), Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, by rw [hx, map_zero]⟩
  | succ j ih =>
    have hchain : ∀ α : ι →₀ ℕ, α.degree = r →
        IsNullHtpy M N (p + 2 * r) (q - 2 * r) (yCoeff α x.1) := by
      intro α hα
      refine hnull _ _ hq _ ⟨hα ▸ isBimodHom_yCoeff hx α, fun m => ?_⟩
      have h := congrArg (yCoeff α) hc
      rw [yCoeff_comp_left hE hx hα, map_smul, yCoeff_comp_right hD hx hα] at h
      rw [Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
      exact LinearMap.congr_fun h m
    choose h hh heq using hchain
    let L : (ι →₀ ℕ) → biHom M N := fun α =>
      if hα : α.degree = r then ⟨h α hα, (hh α hα).mem_biHom⟩ else 0
    have hL : ∀ α, α.degree = r →
        IsBimodHom M N (p + 2 * α.degree) (q - 1 - 2 * α.degree) (L α).1 := by
      intro α hα
      simp only [L, dif_pos hα, hα]
      exact (hh α hα).congr_deg rfl (by ring)
    set H := ∑ α ∈ (Finset.univ : Finset ι).finsuppAntidiag r, yPair S α (L α) with hHdef
    have hH : H ∈ yMaps S ι M N p (q - 1) r := sum_mem fun α hα =>
      yPair_mem_yMaps (hL α (mem_finsuppAntidiag_univ_iff.mp hα))
        (mem_finsuppAntidiag_univ_iff.mp hα).ge
    have hcoeff : ∀ α, α.degree = r → yCoeff α H.1 = (L α).1 := by
      intro α hα
      rw [hHdef, Prod.fst_sum, map_sum, Finset.sum_eq_single α]
      · rw [yPair_apply, yCoeff_yTerm, if_pos rfl]
      · intro β _ hβ
        rw [yPair_apply, yCoeff_yTerm, if_neg hβ]
      · exact fun h => absurd (mem_finsuppAntidiag_univ_iff.mpr hα) h
    have hx' : x - yBoundary D E q H ∈ yMaps S ι M N p q (r + 1) := by
      refine mem_yMaps_succ (sub_mem hx (yBoundary_mem hD hE hH q)) fun α hα => ?_
      rw [Prod.fst_sub, map_sub, sub_eq_zero, yBoundary_fst, map_add, map_smul,
        yCoeff_comp_left hE hH hα, yCoeff_comp_right hD hH hα, hcoeff α hα]
      refine LinearMap.ext fun m => ?_
      rw [heq α hα m, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
      simp only [L, dif_pos hα, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    have hc' : E.1 ∘ₗ (x - yBoundary D E q H).1 =
        ((q.negOnePow : ℤ) : k) • ((x - yBoundary D E q H).1 ∘ₗ D.1) := by
      rw [Prod.fst_sub, LinearMap.comp_sub, LinearMap.sub_comp, smul_sub, hc,
        yBoundary_anticomm hD hE hH]
    obtain ⟨H', hH', hH'x⟩ := ih hx' (by push_cast; omega) hc' (by omega)
    exact ⟨H + H', add_mem hH (yMaps_anti r.le_succ hH'),
      by rw [map_add, ← hH'x]; abel⟩

/-- A homotopy equivalence lifts to a chain map of curved differentials. -/
theorem exists_yLiftMap (hM : IsHomBounded M) (hN : IsHomBounded N) (hnull : NegHomTrivial M N)
    {D : YPair S ι M M} {E : YPair S ι N N} (hD : IsYLift S lab σ D) (hE : IsYLift S lab σ E)
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N 0 0 f)
    (hfd : ∀ m, f (M.d m) = N.d (f m)) :
    ∃ F ∈ yMaps S ι M N 0 0 0, yCoeff 0 F.1 = f ∧ yComp S E F = yComp S F D := by
  have hf' : yPair S 0 ⟨f, hf.mem_biHom⟩ ∈ yMaps S ι M N 0 0 0 :=
    yPair_mem_yMaps (hf.congr_deg (by simp) (by simp)) le_rfl
  set x := yBoundary D E 1 (yPair S 0 ⟨f, hf.mem_biHom⟩) with hxdef
  have h00 : yPair S (0 : ι →₀ ℕ) ⟨f, hf.mem_biHom⟩ ∈ yMaps S ι M N 0 (1 - 1) 0 := by
    simpa using hf'
  have hx : x ∈ yMaps S ι M N 0 1 1 := by
    refine mem_yMaps_succ (yBoundary_mem hD hE h00 1) fun α hα => ?_
    rw [hxdef, yBoundary_fst, map_add, map_smul, yCoeff_comp_left hE h00 hα,
      yCoeff_comp_right hD h00 hα, (Finsupp.degree_eq_zero_iff α).mp hα, yPair_apply,
      yCoeff_yTerm, if_pos rfl]
    ext m
    simp [hfd]
  obtain ⟨H, hH, hHx⟩ :=
    exists_null hM hN hnull hD hE hx (by norm_num) (yBoundary_anticomm hD hE h00)
  refine ⟨yPair S 0 ⟨f, hf.mem_biHom⟩ - H, sub_mem hf' (yMaps_anti (Nat.zero_le 1) ?_), ?_, ?_⟩
  · simpa using hH
  · rw [Prod.fst_sub, map_sub, yCoeff_eq_zero hH (by simp), sub_zero, yPair_apply,
      yCoeff_yTerm, if_pos rfl]
  · have h0 : yBoundary D E 1 (yPair S 0 ⟨f, hf.mem_biHom⟩ - H) = 0 := by
      rw [map_sub, ← hxdef, ← hHx, sub_self]
    rw [yBoundary_one, sub_eq_zero] at h0
    exact h0

/-- Chain maps of curved differentials that agree modulo `y` are homotopic. -/
theorem exists_yHomotopy (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hnull : NegHomTrivial M N) {D : YPair S ι M M} {E : YPair S ι N N}
    (hD : IsYLift S lab σ D) (hE : IsYLift S lab σ E) {F F' : YPair S ι M N}
    (hF : F ∈ yMaps S ι M N 0 0 0) (hF' : F' ∈ yMaps S ι M N 0 0 0)
    (hFD : yComp S E F = yComp S F D) (hF'D : yComp S E F' = yComp S F' D)
    {h : M.carrier →ₗ[k] N.carrier} (hh : IsBimodHom M N 0 (-1) h)
    (heq : ∀ m, yCoeff 0 F.1 m - yCoeff 0 F'.1 m = N.d (h m) + h (M.d m)) :
    ∃ H ∈ yMaps S ι M N 0 (-1) 0, F - F' = yComp S E H + yComp S H D := by
  have hh' : yPair S 0 ⟨h, hh.mem_biHom⟩ ∈ yMaps S ι M N 0 (0 - 1) 0 :=
    yPair_mem_yMaps (hh.congr_deg (by simp) (by simp)) le_rfl
  set x := F - F' - yBoundary D E 0 (yPair S 0 ⟨h, hh.mem_biHom⟩) with hxdef
  have hx : x ∈ yMaps S ι M N 0 0 1 := by
    refine mem_yMaps_succ (sub_mem (sub_mem hF hF') (yBoundary_mem hD hE hh' 0)) fun α hα => ?_
    rw [hxdef, Prod.fst_sub, Prod.fst_sub, map_sub, map_sub, yBoundary_fst, map_add, map_smul,
      yCoeff_comp_left hE hh' hα, yCoeff_comp_right hD hh' hα,
      (Finsupp.degree_eq_zero_iff α).mp hα, yPair_apply, yCoeff_yTerm, if_pos rfl]
    ext m
    simp [heq]
  have hc : E.1 ∘ₗ x.1 = (((0 : ℤ).negOnePow : ℤ) : k) • (x.1 ∘ₗ D.1) := by
    have h1 : E.1 ∘ₗ F.1 = F.1 ∘ₗ D.1 := congrArg Prod.fst hFD
    have h2 : E.1 ∘ₗ F'.1 = F'.1 ∘ₗ D.1 := congrArg Prod.fst hF'D
    rw [hxdef]
    simp only [Prod.fst_sub, LinearMap.comp_sub, LinearMap.sub_comp, smul_sub,
      yBoundary_anticomm hD hE hh', h1, h2]
    simp
  obtain ⟨H, hH, hHx⟩ := exists_null hM hN hnull hD hE hx (by norm_num) hc
  refine ⟨yPair S 0 ⟨h, hh.mem_biHom⟩ + H, add_mem ?_ (yMaps_anti (Nat.zero_le 1) ?_), ?_⟩
  · simpa using hh'
  · simpa using hH
  · have h1 : F - F' = yBoundary D E 0 (yPair S 0 ⟨h, hh.mem_biHom⟩ + H) := by
      rw [map_add, ← hHx, hxdef]
      abel
    rw [h1, yBoundary_zero]

/-- A homotopy equivalence of complexes gives one of any curved differentials `d + O(y)` of
equal curvature on them. -/
theorem exists_yHtpyEquiv (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hMN : NegHomTrivial M N) (hNM : NegHomTrivial N M) (hMM : NegHomTrivial M M)
    (hNN : NegHomTrivial N N) (e : HtpyData M N) {D : YPair S ι M M} {E : YPair S ι N N}
    (hD : IsYLift S lab σ D) (hE : IsYLift S lab σ E) :
    ∃ F ∈ yMaps S ι M N 0 0 0, ∃ G ∈ yMaps S ι N M 0 0 0,
      ∃ H ∈ yMaps S ι M M 0 (-1) 0, ∃ H' ∈ yMaps S ι N N 0 (-1) 0,
        yCoeff 0 F.1 = e.f ∧ yComp S E F = yComp S F D ∧ yComp S D G = yComp S G E ∧
          yComp S G F - yId S ι M = yComp S D H + yComp S H D ∧
          yComp S F G - yId S ι N = yComp S E H' + yComp S H' E := by
  obtain ⟨F, hF, hF0, hFD⟩ := exists_yLiftMap hM hN hMN hD hE e.hf e.f_d
  obtain ⟨G, hG, hG0, hGE⟩ := exists_yLiftMap hN hM hNM hE hD e.hg e.g_d
  have hid : ∀ (X : BimoduleComplex k n) (A : YPair S ι X X),
      yComp S A (yId S ι X) = yComp S (yId S ι X) A := fun X A => rfl
  have hcomp : ∀ {X Y : BimoduleComplex k n} {A : YPair S ι X X} {B : YPair S ι Y Y}
      {u : YPair S ι X Y} {v : YPair S ι Y X}, yComp S B u = yComp S u A →
      yComp S A v = yComp S v B → yComp S A (yComp S v u) = yComp S (yComp S v u) A := by
    intro X Y A B u v hu hv
    simp only [yComp, Prod.ext_iff] at hu hv ⊢
    constructor
    · rw [← LinearMap.comp_assoc, hv.1, LinearMap.comp_assoc, hu.1, LinearMap.comp_assoc]
    · rw [← LinearMap.comp_assoc, hv.2, LinearMap.comp_assoc, hu.2, LinearMap.comp_assoc]
  have hc0 : ∀ {X Y : BimoduleComplex k n} {u : YPair S ι X Y} {v : YPair S ι Y X},
      u ∈ yMaps S ι X Y 0 0 0 → v ∈ yMaps S ι Y X 0 0 0 →
      yCoeff 0 (yComp S v u).1 = yCoeff 0 v.1 ∘ₗ yCoeff 0 u.1 := by
    intro X Y u v hu hv
    obtain ⟨L, hL, hv'⟩ := exists_leading hv
    have hz : ∀ α ∈ (Finset.univ : Finset ι).finsuppAntidiag 0, α = 0 := fun α hα =>
      (Finsupp.degree_eq_zero_iff α).mp (mem_finsuppAntidiag_univ_iff.mp hα)
    rw [Finset.sum_eq_single 0 (fun α hα h => absurd (hz α hα) h)
      (fun h => absurd (mem_finsuppAntidiag_univ_iff.mpr (map_zero _)) h)] at hv'
    have h := yCoeff_eq_zero (yMaps_comp hv' hu) (α := 0) (by simp)
    rw [Prod.fst_sub, LinearMap.sub_comp, map_sub, sub_eq_zero] at h
    rw [h, yPair_apply, yTerm_zero_left, yCoeff_lTensor_comp, hL 0 (map_zero _)]
  have hid0 : ∀ (X : BimoduleComplex k n) (m : X.carrier), yCoeff 0 (yId S ι X).1 m = m :=
    fun X m => by simp [yCoeff_apply, coeffPart_tmul]
  obtain ⟨H, hH, hHeq⟩ := exists_yHomotopy hM hM hMM hD hD
    (by simpa using yMaps_comp hG hF) yId_mem (hcomp hFD hGE) (hid M D) e.hh
    (fun m => by rw [hc0 hF hG, hid0, hF0, hG0]; exact e.gf m)
  obtain ⟨H', hH', hH'eq⟩ := exists_yHomotopy hN hN hNN hE hE
    (by simpa using yMaps_comp hF hG) yId_mem (hcomp hGE hFD) (hid N E) e.hh'
    (fun m => by rw [hc0 hG hF, hid0, hF0, hG0]; exact e.fg m)
  exact ⟨F, hF, G, hG, H, hH, H', hH', hF0, hFD, hGE, hHeq, hH'eq⟩

end

end BimoduleComplex

end Soergel
