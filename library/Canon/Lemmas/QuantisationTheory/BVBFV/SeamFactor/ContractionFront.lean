/-
The contraction along a seam with one entry in front of the outer variables of a piece.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.SlotTerm
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# An entry in front of the outer variables

If a dependence on an entry `x` in front expands in the dependence without it, a second one, and
terms with one pair of the seam less, then so does the contraction: a term on `k + 1` points with
one pair taken out is a term on `k` points, and the `k + 1` places of the pair cancel against the
factorial of Wick's rule.

## Main results

* `QuantisationTheory.BVBFV.seamTerm_cons_left`
* `QuantisationTheory.BVBFV.coeff_contraction_cons_left`
* `QuantisationTheory.BVBFV.seamTerm_cons_right`
* `QuantisationTheory.BVBFV.coeff_contraction_cons_right`
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type}

/-- The parameters of a list are those of one entry and of the list without it. -/
theorem listDegree_eq_add_eraseIdx {W : GradedSpace} (a : List W.Point) (j : Fin a.length) :
    W.listDegree a = W.degree (a.get j).1 + W.listDegree (a.eraseIdx j) := by
  have h := (((List.getElem_cons_eraseIdx_perm j.2).map fun x : W.Point => W.degree x.1).sum_eq).symm
  simpa [GradedSpace.listDegree] using h

/-- A change of the parameters of the outer variables. -/
theorem contractionSign_add {k : ℕ} (q : Fin k → Fin (n + 1)) (e d : ℤ) :
    contractionSign n q (e + d) =
      contractionSign n q e * signParity ((∑ r, seamParity n (q r)) * d) := by
  show signParity _ = signParity _ * signParity _
  rw [← signParity_add]
  refine signParity_congr ?_
  simp only [seamParity]
  push_cast
  ring

section Term

variable {k : ℕ} {f f' : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}

/-- **A term with one entry in front**, from an expansion of the dependence at this entry. -/
theorem seamTerm_cons_left (h : SeamContractible G f f₂) (h' : SeamContractible G f' f₂)
    {x : (c₁.gaugeData.variables ι).Point} {a : List (c₁.gaugeData.variables ι).Point}
    {b : List (c₂.gaugeData.variables ι).Point} {i : Fin k → ι} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}
    (zc : Fin a.length → ℂ) (μ : (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hμ : ∀ q, IsSeamKernelA G f₂ b i q K₂ e₂ (μ q))
    (w : Fin k → (Fin k → Fin (n + 1)) → ℂ) (κc : Fin k → (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hhom : ∀ r q, IsBlockHomogeneous G (κc r q) fun j => n - (q j : ℕ))
    (hint : ∀ r q (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)),
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun j =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1) j y) (κc r q)))
    (hexp : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ j, formsOn P₁ (Set.range G.seam₁) (q j : ℕ)),
      (PowerSeries.coeff K₁
        (f (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ x :: a))).coeff e₁ =
        signParity ((∑ r, seamParity n (q r)) * (c₁.gaugeData.variables ι).degree x.1) *
            (PowerSeries.coeff K₁
              (f' (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ a))).coeff e₁ +
          (∑ j : Fin a.length,
            signParity ((∑ r, seamParity n (q r)) * (c₁.gaugeData.variables ι).degree x.1 +
                (∑ r, seamParity n (q r)) * (c₁.gaugeData.variables ι).degree (a.get j).1) *
              zc j * (PowerSeries.coeff K₁ (f
                (List.ofFn (fun j => seamVariableB G (i j) (β j)) ++ a.eraseIdx j))).coeff (e₁ + 1)) +
          ∑ r, w r q * configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun j =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1) j y) (κc r q)))
    (hF : ∀ r, IsConfigurationIntegrable P.orientation G.seamOrientation fun y z v =>
      ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).degree x.1 +
          (c₁.gaugeData.variables ι).listDegree a) * interleavingSign n q * w r q *
        kernelProduct G (κc r q) (μ q) y z v) :
    seamTerm G f f₂ (x :: a) b i K₁ K₂ e₁ e₂ =
      seamTerm G f' f₂ a b i K₁ K₂ e₁ e₂ +
        (∑ j : Fin a.length, zc j * seamTerm G f f₂ (a.eraseIdx j) b i K₁ K₂ (e₁ + 1) e₂) +
        ∑ r, configurationIntegral P.orientation G.seamOrientation fun y z v =>
          ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).degree x.1 +
              (c₁.gaugeData.variables ι).listDegree a) * interleavingSign n q * w r q *
            kernelProduct G (κc r q) (μ q) y z v := by
  classical
  choose κ₀ hκ₀ using fun q => h'.kernelB a i q K₁ e₁
  choose κj hκj using fun (j : Fin a.length) q => h.kernelB (a.eraseIdx j) i q K₁ (e₁ + 1)
  set dx := (c₁.gaugeData.variables ι).degree x.1
  set d := (c₁.gaugeData.variables ι).listDegree a with hd
  set z : (Fin k → Fin (n + 1)) → Unit ⊕ Fin a.length ⊕ Fin k → ℂ := fun q => Sum.elim
    (fun _ => signParity ((∑ r, seamParity n (q r)) * dx))
    (Sum.elim (fun j => signParity ((∑ r, seamParity n (q r)) * dx +
        (∑ r, seamParity n (q r)) * (c₁.gaugeData.variables ι).degree (a.get j).1) * zc j)
      fun r => w r q)
  set κ : Unit ⊕ Fin a.length ⊕ Fin k → (Fin k → Fin (n + 1)) → SeamKernel G k :=
    Sum.elim (fun _ => κ₀) (Sum.elim κj κc)
  have hs₀ : ∀ q : Fin k → Fin (n + 1), contractionSign n q (dx + d) * signParity ((∑ r, seamParity n (q r)) * dx) =
      contractionSign n q d := fun q => by
    rw [add_comm, contractionSign_add, mul_assoc, signParity_mul_self, mul_one]
  have hsj : ∀ (q : Fin k → Fin (n + 1)) (j : Fin a.length), contractionSign n q (dx + d) *
      signParity ((∑ r, seamParity n (q r)) * dx +
        (∑ r, seamParity n (q r)) * (c₁.gaugeData.variables ι).degree (a.get j).1) =
      contractionSign n q ((c₁.gaugeData.variables ι).listDegree (a.eraseIdx j)) := fun q j => by
    rw [signParity_add, ← mul_assoc, hs₀, hd, listDegree_eq_add_eraseIdx a j, add_comm,
      contractionSign_add, mul_assoc, signParity_mul_self, mul_one]
  have hfun₀ : (fun y v u => ∑ q, contractionSign n q (dx + d) * interleavingSign n q *
      z q (Sum.inl ()) * kernelProduct G (κ₀ q) (μ q) y v u) = signedKernelSum G d κ₀ μ := by
    funext y v u
    simp only [signedKernelSum, z, Sum.elim_inl]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hs₀ q]
    ring
  have hfunj : ∀ j : Fin a.length, (fun y v u => ∑ q, contractionSign n q (dx + d) *
      interleavingSign n q * z q (Sum.inr (Sum.inl j)) * kernelProduct G (κj j q) (μ q) y v u) =
      fun y v u => zc j * signedKernelSum G
        ((c₁.gaugeData.variables ι).listDegree (a.eraseIdx j)) (κj j) μ y v u := fun j => by
    funext y v u
    simp only [signedKernelSum, z, Sum.elim_inr, Sum.elim_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hsj q j]
    ring
  rw [seamTerm_eq_sum_left (G := G) (f₁ := f) (f₂ := f₂) (a := x :: a) Finset.univ z κ
    (fun j _ q => ?_) (fun j _ q β => ?_) (fun q β => ?_) μ hμ fun j _ => ?_]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    simp only [κ, Sum.elim_inl, Sum.elim_inr, GradedSpace.listDegree, List.map_cons, List.sum_cons]
    simp only [Fintype.sum_unique]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)) rfl
    · rw [seamTerm_eq hκ₀ hμ]
      exact congrArg _ hfun₀
    · rw [seamTerm_eq (hκj j) hμ]
      refine (congrArg _ (hfunj j)).trans ?_
      rw [BVBFV.configurationIntegral_mul_left]
  · rcases j with u | j | r
    exacts [(hκ₀ q).1, (hκj j q).1, hhom r q]
  · rcases j with u | j | r
    exacts [((hκ₀ q).2 β).1, ((hκj j q).2 β).1, hint r q β]
  · rw [hexp q β, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [z, κ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, ← ((hκ₀ q).2 β).2,
      fun j => ((hκj j q).2 β).2.symm]
    ring
  · rcases j with u | j | r
    · exact hfun₀ ▸ h'.integrable a b i K₁ K₂ e₁ e₂ κ₀ μ hκ₀ hμ
    · exact (hfunj j).symm ▸
        (h.integrable (a.eraseIdx j) b i K₁ K₂ (e₁ + 1) e₂ (κj j) μ (hκj j) hμ).mul_left (zc j)
    · exact hF r

variable {f₂' : List (c₂.gaugeData.variables ι).Point → StateRing}

/-- **A term with one entry in front on the second piece**, the first dependence vanishing unless
the fields on the seam have the parity `D`. -/
theorem seamTerm_cons_right (h : SeamContractible G f f₂) (h' : SeamContractible G f f₂')
    {x : (c₂.gaugeData.variables ι).Point} {a : List (c₁.gaugeData.variables ι).Point}
    {b : List (c₂.gaugeData.variables ι).Point} {i : Fin k → ι} {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}
    (zc : Fin b.length → ℂ) (D : ℤ) (κ : (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hκ : ∀ q, IsSeamKernelB G f a i q K₁ e₁ (κ q))
    (hκD : ∀ q : Fin k → Fin (n + 1), ((∑ r, seamParity n (q r) : ℤ) : ZMod 2) ≠ (D : ZMod 2) →
      ∀ μ y z v, kernelProduct G (κ q) μ y z v = 0)
    (w : Fin k → (Fin k → Fin (n + 1)) → ℂ) (μc : Fin k → (Fin k → Fin (n + 1)) → SeamKernel G k)
    (hhom : ∀ r q, IsBlockHomogeneous G (μc r q) fun j => (q j : ℕ))
    (hint : ∀ r q (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))),
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun j =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1) j y) (μc r q)))
    (hexp : ∀ (q : Fin k → Fin (n + 1))
      (α : ∀ j, formsOn P₂ (Set.range G.seam₂) (n - (q j : ℕ))),
      (PowerSeries.coeff K₂
        (f₂ (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ x :: b))).coeff e₂ =
        signParity ((∑ r, seamParity n (q r)) * (c₂.gaugeData.variables ι).degree x.1) *
            (PowerSeries.coeff K₂
              (f₂' (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ b))).coeff e₂ +
          (∑ j : Fin b.length,
            signParity ((∑ r, seamParity n (q r)) * (c₂.gaugeData.variables ι).degree x.1 +
                (∑ r, seamParity n (q r)) * (c₂.gaugeData.variables ι).degree (b.get j).1) *
              zc j * (PowerSeries.coeff K₂ (f₂
                (List.ofFn (fun j => seamVariableA G (i j) (α j)) ++ b.eraseIdx j))).coeff (e₂ + 1)) +
          ∑ r, w r q * configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun j =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1) j y) (μc r q)))
    (hF : ∀ r, IsConfigurationIntegrable P.orientation G.seamOrientation fun y z v =>
      ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w r q * kernelProduct G (κ q) (μc r q) y z v) :
    seamTerm G f f₂ a (x :: b) i K₁ K₂ e₁ e₂ =
      signParity (D * (c₂.gaugeData.variables ι).degree x.1) * seamTerm G f f₂' a b i K₁ K₂ e₁ e₂ +
        (∑ j : Fin b.length, signParity (D * (c₂.gaugeData.variables ι).degree x.1 +
            D * (c₂.gaugeData.variables ι).degree (b.get j).1) * zc j *
          seamTerm G f f₂ a (b.eraseIdx j) i K₁ K₂ e₁ (e₂ + 1)) +
        ∑ r, configurationIntegral P.orientation G.seamOrientation fun y z v =>
          ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) *
            interleavingSign n q * w r q * kernelProduct G (κ q) (μc r q) y z v := by
  classical
  choose μ₀ hμ₀ using fun q => h'.kernelA b i q K₂ e₂
  choose μj hμj using fun (j : Fin b.length) q => h.kernelA (b.eraseIdx j) i q K₂ (e₂ + 1)
  set dx := (c₂.gaugeData.variables ι).degree x.1
  set d := (c₁.gaugeData.variables ι).listDegree a
  set z : (Fin k → Fin (n + 1)) → Unit ⊕ Fin b.length ⊕ Fin k → ℂ := fun q => Sum.elim
    (fun _ => signParity ((∑ r, seamParity n (q r)) * dx))
    (Sum.elim (fun j => signParity ((∑ r, seamParity n (q r)) * dx +
        (∑ r, seamParity n (q r)) * (c₂.gaugeData.variables ι).degree (b.get j).1) * zc j)
      fun r => w r q)
  set μ : Unit ⊕ Fin b.length ⊕ Fin k → (Fin k → Fin (n + 1)) → SeamKernel G k :=
    Sum.elim (fun _ => μ₀) (Sum.elim μj μc)
  -- where the first kernel acts, the parity is `D`
  have hswap : ∀ (q : Fin k → Fin (n + 1)) (t : ℤ) (m : SeamKernel G k) y v u,
      signParity ((∑ r, seamParity n (q r)) * t) * kernelProduct G (κ q) m y v u =
        signParity (D * t) * kernelProduct G (κ q) m y v u := fun q t m y v u => by
    by_cases hq : ((∑ r, seamParity n (q r) : ℤ) : ZMod 2) = (D : ZMod 2)
    · rw [signParity_congr (show (((∑ r, seamParity n (q r)) * t : ℤ) : ZMod 2) =
        ((D * t : ℤ) : ZMod 2) by rw [Int.cast_mul, hq, Int.cast_mul])]
    · rw [hκD q hq, mul_zero, mul_zero]
  have hfun₀ : (fun y v u => ∑ q, contractionSign n q d * interleavingSign n q *
      z q (Sum.inl ()) * kernelProduct G (κ q) (μ₀ q) y v u) =
      fun y v u => signParity (D * dx) * signedKernelSum G d κ μ₀ y v u := by
    funext y v u
    simp only [signedKernelSum, z, Sum.elim_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    linear_combination (contractionSign n q d * interleavingSign n q) * hswap q dx (μ₀ q) y v u
  have hfunj : ∀ j : Fin b.length, (fun y v u => ∑ q, contractionSign n q d *
      interleavingSign n q * z q (Sum.inr (Sum.inl j)) * kernelProduct G (κ q) (μj j q) y v u) =
      fun y v u => (signParity (D * dx + D * (c₂.gaugeData.variables ι).degree (b.get j).1) *
        zc j) * signedKernelSum G d κ (μj j) y v u := fun j => by
    funext y v u
    simp only [signedKernelSum, z, Sum.elim_inr, Sum.elim_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_add D, ← mul_add (∑ r, seamParity n (q r))]
    linear_combination (contractionSign n q d * interleavingSign n q * zc j) *
      hswap q (dx + (c₂.gaugeData.variables ι).degree (b.get j).1) (μj j q) y v u
  rw [seamTerm_eq_sum_right (G := G) (f₁ := f) (f₂ := f₂) (b := x :: b) Finset.univ z μ
    (fun j _ q => ?_) (fun j _ q α => ?_) (fun q α => ?_) κ hκ fun j _ => ?_]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    simp only [μ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)) rfl
    · rw [seamTerm_eq hκ hμ₀]
      refine (congrArg _ hfun₀).trans ?_
      rw [BVBFV.configurationIntegral_mul_left]
    · rw [seamTerm_eq hκ (hμj j)]
      refine (congrArg _ (hfunj j)).trans ?_
      rw [BVBFV.configurationIntegral_mul_left]
  · rcases j with u | j | r
    exacts [(hμ₀ q).1, (hμj j q).1, hhom r q]
  · rcases j with u | j | r
    exacts [((hμ₀ q).2 α).1, ((hμj j q).2 α).1, hint r q α]
  · rw [hexp q α, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [z, μ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, ← ((hμ₀ q).2 α).2,
      fun j => ((hμj j q).2 α).2.symm]
    ring
  · rcases j with u | j | r
    · exact hfun₀.symm ▸
        (h'.integrable a b i K₁ K₂ e₁ e₂ κ μ₀ hκ hμ₀).mul_left (signParity (D * dx))
    · exact (hfunj j).symm ▸
        (h.integrable a (b.eraseIdx j) i K₁ K₂ e₁ (e₂ + 1) κ (μj j) hκ (hμj j)).mul_left
          (signParity (D * dx + D * (c₂.gaugeData.variables ι).degree (b.get j).1) * zc j)
    · exact hF r

end Term

section Contraction

variable [Fintype ι] {f f' : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}

/-- A sum over the shifted powers. -/
theorem finsum_add_one {M : Type*} [AddCommMonoid M] (T : ℤ → ℤ → M) (e : ℤ) (k : ℕ) :
    ∑ᶠ e₁, T (e₁ + 1) (e - e₁ - k) = ∑ᶠ e₁, T e₁ (e + 1 - e₁ - k) := by
  refine Eq.trans (finsum_congr fun e₁ => ?_)
    (finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun e₁ => T e₁ (e + 1 - e₁ - k)))
  show _ = T (e₁ + 1) _
  congr 1
  show _ = e + 1 - (e₁ + 1) - k
  ring

/-- The places of one letter among the components. -/
theorem sum_ite_succAbove {M : Type*} [AddCommMonoid M] [DecidableEq ι] (k : ℕ) (i₀ : ι)
    (g : (Fin k → ι) → M) :
    (∑ i : Fin (k + 1) → ι, ∑ r, if i r = i₀ then g (fun j => i (r.succAbove j)) else 0) =
      (k + 1) • ∑ i, g i := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr (g := fun _ => ∑ i, g i) rfl fun r _ => ?_).trans (by simp)
  rw [← (Fin.insertNthEquiv (fun _ => ι) r).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i₀ (fun a _ ha => Finset.sum_eq_zero fun i _ => by
      simp [Fin.insertNthEquiv, ha]) (by simp)]
  simp [Fin.insertNthEquiv]

/-- **The contraction with one entry in front.** -/
theorem coeff_contraction_cons_left [DecidableEq ι] (h : SeamContractible G f f₂)
    (h' : SeamContractible G f' f₂)
    {x : (c₁.gaugeData.variables ι).Point} {a : List (c₁.gaugeData.variables ι).Point}
    {b : List (c₂.gaugeData.variables ι).Point} (zc : Fin a.length → ℂ) (i₀ : ι) (C : ℂ)
    (α : (c₂.gaugeData.variables ι).Point)
    (hT₀ : ∀ (i : Fin 0 → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ),
      seamTerm G f f₂ (x :: a) b i K₁ K₂ e₁ e₂ = seamTerm G f' f₂ a b i K₁ K₂ e₁ e₂ +
        ∑ j : Fin a.length, zc j * seamTerm G f f₂ (a.eraseIdx j) b i K₁ K₂ (e₁ + 1) e₂)
    (hT : ∀ {k : ℕ} (i : Fin (k + 1) → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ),
      seamTerm G f f₂ (x :: a) b i K₁ K₂ e₁ e₂ = seamTerm G f' f₂ a b i K₁ K₂ e₁ e₂ +
        (∑ j : Fin a.length, zc j * seamTerm G f f₂ (a.eraseIdx j) b i K₁ K₂ (e₁ + 1) e₂) +
        ∑ r, if i r = i₀ then C * seamTerm G f f₂ a (α :: b) (fun j => i (r.succAbove j))
          K₁ K₂ (e₁ + 1) e₂ else 0)
    {u u' uc : StateRing} {uj : Fin a.length → StateRing}
    (hu : IsCompositeSeamContraction G f f₂ (x :: a) b u)
    (hu' : IsCompositeSeamContraction G f' f₂ a b u')
    (huj : ∀ j : Fin a.length, IsCompositeSeamContraction G f f₂ (a.eraseIdx j) b (uj j))
    (huc : IsCompositeSeamContraction G f f₂ a (α :: b) uc) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K u).coeff e = (PowerSeries.coeff K u').coeff e +
      (∑ j, zc j * (PowerSeries.coeff K (uj j)).coeff (e + 1)) +
      Complex.I * (-1) ^ (n + 1) * C * (PowerSeries.coeff K uc).coeff e := by
  obtain ⟨m₁, h₁⟩ := h.vanish (x :: a) K
  obtain ⟨m₂, h₂⟩ := h'.vanish a K
  obtain ⟨m₃, h₃⟩ := h.vanish a K
  choose mj hj using fun j : Fin a.length => h.vanish (a.eraseIdx j) K
  set M := max (max m₁ m₂) (max m₃ (Finset.univ.sup mj))
  have hle : m₁ ≤ M ∧ m₂ ≤ M ∧ m₃ ≤ M ∧ ∀ j, mj j ≤ M := by
    refine ⟨?_, ?_, ?_, fun j => ?_⟩
    iterate 3 omega
    have := Finset.le_sup (f := mj) (Finset.mem_univ j)
    omega
  set ν : ℂ := Complex.I * (-1) ^ (n + 1)
  rw [coeff_eq_contractionCoeff h hu (VanishesBeyond.mono h₁ (show m₁ ≤ M + 1 by omega)),
    coeff_eq_contractionCoeff h' hu' (VanishesBeyond.mono h₂ (show m₂ ≤ M + 1 by omega)),
    coeff_eq_contractionCoeff h huc (VanishesBeyond.mono h₃ hle.2.2.1),
    Finset.sum_congr rfl fun j _ => by
      rw [coeff_eq_contractionCoeff h (huj j)
        (VanishesBeyond.mono (hj j) (show mj j ≤ M + 1 by have := hle.2.2.2 j; omega)) (e + 1)]]
  -- the sums at one number of pairs
  set inner : ∀ k : ℕ, ((Fin k → ι) → ℕ → ℤ → ℤ → ℂ) → ℤ → ℂ := fun k T e' =>
    ∑ i : Fin k → ι, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ, T i K' e₁ (e' - e₁ - k)
  have hfin : ∀ {k : ℕ} (i : Fin k → ι) (K₁ K₂ : ℕ) (a' : List (c₁.gaugeData.variables ι).Point)
      (b' : List (c₂.gaugeData.variables ι).Point) (g : ℤ → ℤ),
      (support fun e₁ => seamTerm G f f₂ a' b' i K₁ K₂ (e₁ + 1) (g e₁)).Finite := by
    intro k i K₁ K₂ a' b' g
    refine ((finite_support_seamTerm h a' b' i K₁ K₂ fun e₁ => g (e₁ - 1)).preimage
      (add_left_injective (1 : ℤ)).injOn).subset fun e₁ he => ?_
    simpa using he
  have hsplit : ∀ {k : ℕ} (i : Fin k → ι) (K' : ℕ),
      (∑ᶠ e₁ : ℤ, (seamTerm G f' f₂ a b i K' (K - K') e₁ (e - e₁ - k) +
        ∑ j : Fin a.length, zc j *
          seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K') (e₁ + 1) (e - e₁ - k))) =
      (∑ᶠ e₁ : ℤ, seamTerm G f' f₂ a b i K' (K - K') e₁ (e - e₁ - k)) +
        ∑ j : Fin a.length, zc j * ∑ᶠ e₁ : ℤ,
          seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K') e₁ (e + 1 - e₁ - k) := by
    intro k i K'
    have hf : ∀ j ∈ (Finset.univ : Finset (Fin a.length)), (support fun e₁ : ℤ => zc j *
        seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K') (e₁ + 1) (e - e₁ - k)).Finite :=
      fun j _ => (hfin i K' (K - K') _ b fun e₁ => e - e₁ - k).subset fun _ => right_ne_zero_of_mul
    rw [finsum_add_distrib (finite_support_seamTerm h' a b i K' (K - K') fun e₁ => e - e₁ - k)
      (((Finset.univ : Finset (Fin a.length)).finite_toSet.biUnion fun j hj => hf j hj).subset
        (Finset.support_sum _ _)), finsum_sum_comm _ _ hf]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [← mul_finsum, finsum_add_one (fun e₁ e₂ =>
      seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K') e₁ e₂)]
  have hk₀ : inner 0 (fun i K' => seamTerm G f f₂ (x :: a) b i K' (K - K')) e =
      inner 0 (fun i K' => seamTerm G f' f₂ a b i K' (K - K')) e +
        ∑ j : Fin a.length, zc j *
          inner 0 (fun i K' => seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K')) (e + 1) := by
    simp only [inner, hT₀, hsplit, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have hk : ∀ k, inner (k + 1) (fun i K' => seamTerm G f f₂ (x :: a) b i K' (K - K')) e =
      inner (k + 1) (fun i K' => seamTerm G f' f₂ a b i K' (K - K')) e +
        (∑ j : Fin a.length, zc j *
          inner (k + 1) (fun i K' => seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K')) (e + 1)) +
        (k + 1 : ℂ) * C * inner k (fun i K' => seamTerm G f f₂ a (α :: b) i K' (K - K')) e := by
    intro k
    set g : (Fin k → ι) → ℂ := fun i => ∑ K' ∈ Finset.range (K + 1),
      ∑ᶠ e₁ : ℤ, C * seamTerm G f f₂ a (α :: b) i K' (K - K') (e₁ + 1) (e - e₁ - (k + 1 : ℕ))
    have hi : ∀ i : Fin (k + 1) → ι, (∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
        seamTerm G f f₂ (x :: a) b i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ))) =
      (∑ K' ∈ Finset.range (K + 1), ((∑ᶠ e₁ : ℤ,
          seamTerm G f' f₂ a b i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ))) +
        ∑ j : Fin a.length, zc j * ∑ᶠ e₁ : ℤ,
          seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K') e₁ (e + 1 - e₁ - (k + 1 : ℕ)))) +
      ∑ r, if i r = i₀ then g (fun j => i (r.succAbove j)) else 0 := by
      intro i
      have hc : ∀ K', ∀ r ∈ (Finset.univ : Finset (Fin (k + 1))), (support fun e₁ : ℤ =>
          if i r = i₀ then C * seamTerm G f f₂ a (α :: b) (fun j => i (r.succAbove j))
            K' (K - K') (e₁ + 1) (e - e₁ - (k + 1 : ℕ)) else 0).Finite := fun K' r _ =>
        (hfin (fun j => i (r.succAbove j)) K' (K - K') a (α :: b)
          fun e₁ => e - e₁ - (k + 1 : ℕ)).subset fun e₁ he => by
            simp only [mem_support] at he ⊢
            exact fun h0 => he (by rw [h0, mul_zero, ite_self])
      rw [show (∑ r, if i r = i₀ then g (fun j => i (r.succAbove j)) else 0) =
          ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ, ∑ r, if i r = i₀ then
            C * seamTerm G f f₂ a (α :: b) (fun j => i (r.succAbove j))
              K' (K - K') (e₁ + 1) (e - e₁ - (k + 1 : ℕ)) else 0 by
        rw [Finset.sum_congr rfl fun K' _ => finsum_sum_comm _ _ (hc K'), Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr
        · rfl
        · simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K' _ => ?_
      rw [finsum_congr fun e₁ => hT i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ)), finsum_add_distrib
        (((finite_support_seamTerm h' a b i K' (K - K') fun e₁ => e - e₁ - (k + 1 : ℕ)).union
          ((Finset.univ : Finset (Fin a.length)).finite_toSet.biUnion fun j _ =>
            (hfin i K' (K - K') (a.eraseIdx j) b fun e₁ => e - e₁ - (k + 1 : ℕ)))).subset
          fun e₁ he => ?_)
        (((Finset.univ : Finset (Fin (k + 1))).finite_toSet.biUnion fun r hr => hc K' r hr).subset
          (Finset.support_sum _ _)), hsplit i K']
      by_contra h0
      simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at h0
      refine he ?_
      dsimp only
      rw [h0.1, zero_add]
      exact Finset.sum_eq_zero fun j _ => by
        rw [h0.2 j (Finset.mem_univ j), mul_zero]
    simp only [inner, hi, Finset.sum_add_distrib]
    rw [sum_ite_succAbove k i₀ g, nsmul_eq_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · simp only [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    · simp only [g, Finset.mul_sum]
      rw [Nat.cast_succ (R := ℂ)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K' _ => ?_
      rw [finsum_add_one (fun e₁ e₂ => C * seamTerm G f f₂ a (α :: b) i K' (K - K') e₁ e₂) e
        (k + 1), ← mul_finsum, ← mul_assoc]
      refine congrArg (fun t : ℂ => (k + 1 : ℂ) * C * t) (finsum_congr fun e₁ => ?_)
      congr 1
      push_cast
      ring
  -- the sum over the numbers of pairs
  have hpre : ∀ k : ℕ, ν ^ (k + 1) / ((k + 1).factorial : ℂ) * (k + 1) =
      ν * (ν ^ k / (k.factorial : ℂ)) := fun k => by
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    field_simp
  show ∑ k ∈ Finset.range (M + 1 + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂ (x :: a) b i K' (K - K')) e =
    ∑ k ∈ Finset.range (M + 1 + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f' f₂ a b i K' (K - K')) e +
    (∑ j, zc j * ∑ k ∈ Finset.range (M + 1 + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K')) (e + 1)) +
    ν * C * ∑ k ∈ Finset.range (M + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂ a (α :: b) i K' (K - K')) e
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin a.length), ← Finset.sum_add_distrib,
    Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' (fun k => ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f' f₂ a b i K' (K - K')) e +
      ∑ j, zc j * (ν ^ k / (k.factorial : ℂ) *
        inner k (fun i K' => seamTerm G f f₂ (a.eraseIdx j) b i K' (K - K')) (e + 1))) (M + 1),
    add_right_comm, ← Finset.sum_add_distrib, hk₀]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
  · rw [hk k, mul_add, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · linear_combination (C * inner k (fun i K' => seamTerm G f f₂ a (α :: b) i K' (K - K')) e) *
        hpre k
  · rw [mul_add]
    exact congrArg₂ (· + ·) rfl
      ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _))

variable {f₂' : List (c₂.gaugeData.variables ι).Point → StateRing}

/-- **The contraction with one entry in front on the second piece.** -/
theorem coeff_contraction_cons_right [DecidableEq ι] (h : SeamContractible G f f₂)
    (h' : SeamContractible G f f₂')
    {x : (c₂.gaugeData.variables ι).Point} {a : List (c₁.gaugeData.variables ι).Point}
    {b : List (c₂.gaugeData.variables ι).Point} (zs : ℂ) (zc : Fin b.length → ℂ) (i₀ : ι) (C : ℂ)
    (β : (c₁.gaugeData.variables ι).Point)
    (hT₀ : ∀ (i : Fin 0 → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ),
      seamTerm G f f₂ a (x :: b) i K₁ K₂ e₁ e₂ = zs * seamTerm G f f₂' a b i K₁ K₂ e₁ e₂ +
        ∑ j : Fin b.length, zc j * seamTerm G f f₂ a (b.eraseIdx j) i K₁ K₂ e₁ (e₂ + 1))
    (hT : ∀ {k : ℕ} (i : Fin (k + 1) → ι) (K₁ K₂ : ℕ) (e₁ e₂ : ℤ),
      seamTerm G f f₂ a (x :: b) i K₁ K₂ e₁ e₂ = zs * seamTerm G f f₂' a b i K₁ K₂ e₁ e₂ +
        (∑ j : Fin b.length, zc j * seamTerm G f f₂ a (b.eraseIdx j) i K₁ K₂ e₁ (e₂ + 1)) +
        ∑ r, if i r = i₀ then C * seamTerm G f f₂ (β :: a) b (fun j => i (r.succAbove j))
          K₁ K₂ e₁ (e₂ + 1) else 0)
    {u u' uc : StateRing} {uj : Fin b.length → StateRing}
    (hu : IsCompositeSeamContraction G f f₂ a (x :: b) u)
    (hu' : IsCompositeSeamContraction G f f₂' a b u')
    (huj : ∀ j : Fin b.length, IsCompositeSeamContraction G f f₂ a (b.eraseIdx j) (uj j))
    (huc : IsCompositeSeamContraction G f f₂ (β :: a) b uc) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K u).coeff e = zs * (PowerSeries.coeff K u').coeff e +
      (∑ j, zc j * (PowerSeries.coeff K (uj j)).coeff (e + 1)) +
      Complex.I * (-1) ^ (n + 1) * C * (PowerSeries.coeff K uc).coeff e := by
  obtain ⟨m₁, h₁⟩ := h.vanish a K
  obtain ⟨m₂, h₂⟩ := h'.vanish a K
  obtain ⟨m₃, h₃⟩ := h.vanish (β :: a) K
  set M := max (max m₁ m₂) m₃
  set ν : ℂ := Complex.I * (-1) ^ (n + 1)
  rw [coeff_eq_contractionCoeff h hu (VanishesBeyond.mono h₁ (show m₁ ≤ M + 1 by omega)),
    coeff_eq_contractionCoeff h' hu' (VanishesBeyond.mono h₂ (show m₂ ≤ M + 1 by omega)),
    coeff_eq_contractionCoeff h huc (VanishesBeyond.mono h₃ (show m₃ ≤ M by omega)),
    Finset.sum_congr rfl fun j _ => by
      rw [coeff_eq_contractionCoeff h (huj j)
        (VanishesBeyond.mono h₁ (show m₁ ≤ M + 1 by omega)) (e + 1)]]
  -- the sums at one number of pairs
  set inner : ∀ k : ℕ, ((Fin k → ι) → ℕ → ℤ → ℤ → ℂ) → ℤ → ℂ := fun k T e' =>
    ∑ i : Fin k → ι, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ, T i K' e₁ (e' - e₁ - k)
  have hshift : ∀ (k : ℕ) (e₁ : ℤ), e - e₁ - k + 1 = e + 1 - e₁ - k := fun k e₁ => by ring
  have hsplit : ∀ {k : ℕ} (i : Fin k → ι) (K' : ℕ),
      (∑ᶠ e₁ : ℤ, (zs * seamTerm G f f₂' a b i K' (K - K') e₁ (e - e₁ - k) +
        ∑ j : Fin b.length, zc j *
          seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K') e₁ (e - e₁ - k + 1))) =
      zs * (∑ᶠ e₁ : ℤ, seamTerm G f f₂' a b i K' (K - K') e₁ (e - e₁ - k)) +
        ∑ j : Fin b.length, zc j * ∑ᶠ e₁ : ℤ,
          seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K') e₁ (e + 1 - e₁ - k) := by
    intro k i K'
    have hf : ∀ j ∈ (Finset.univ : Finset (Fin b.length)), (support fun e₁ : ℤ => zc j *
        seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K') e₁ (e - e₁ - k + 1)).Finite :=
      fun j _ => (finite_support_seamTerm h a _ i K' (K - K') fun e₁ => e - e₁ - k + 1).subset
        fun _ => right_ne_zero_of_mul
    have hzs : (support fun e₁ : ℤ =>
        zs * seamTerm G f f₂' a b i K' (K - K') e₁ (e - e₁ - k)).Finite :=
      (finite_support_seamTerm h' a b i K' (K - K') fun e₁ => e - e₁ - k).subset
        fun _ => right_ne_zero_of_mul
    rw [finsum_add_distrib hzs
      (((Finset.univ : Finset (Fin b.length)).finite_toSet.biUnion fun j hj => hf j hj).subset
        (Finset.support_sum _ _)), finsum_sum_comm _ _ hf, ← mul_finsum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    simp only [← mul_finsum, hshift]
  have hk₀ : inner 0 (fun i K' => seamTerm G f f₂ a (x :: b) i K' (K - K')) e =
      zs * inner 0 (fun i K' => seamTerm G f f₂' a b i K' (K - K')) e +
        ∑ j : Fin b.length, zc j *
          inner 0 (fun i K' => seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K')) (e + 1) := by
    simp only [inner, hT₀, hsplit, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (by simp only [Finset.mul_sum]) ?_
    simp only [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have hk : ∀ k, inner (k + 1) (fun i K' => seamTerm G f f₂ a (x :: b) i K' (K - K')) e =
      zs * inner (k + 1) (fun i K' => seamTerm G f f₂' a b i K' (K - K')) e +
        (∑ j : Fin b.length, zc j *
          inner (k + 1) (fun i K' => seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K')) (e + 1)) +
        (k + 1 : ℂ) * C * inner k (fun i K' => seamTerm G f f₂ (β :: a) b i K' (K - K')) e := by
    intro k
    set g : (Fin k → ι) → ℂ := fun i => ∑ K' ∈ Finset.range (K + 1),
      ∑ᶠ e₁ : ℤ, C * seamTerm G f f₂ (β :: a) b i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ) + 1)
    have hi : ∀ i : Fin (k + 1) → ι, (∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
        seamTerm G f f₂ a (x :: b) i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ))) =
      (∑ K' ∈ Finset.range (K + 1), (zs * (∑ᶠ e₁ : ℤ,
          seamTerm G f f₂' a b i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ))) +
        ∑ j : Fin b.length, zc j * ∑ᶠ e₁ : ℤ,
          seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K') e₁ (e + 1 - e₁ - (k + 1 : ℕ)))) +
      ∑ r, if i r = i₀ then g (fun j => i (r.succAbove j)) else 0 := by
      intro i
      have hc : ∀ K', ∀ r ∈ (Finset.univ : Finset (Fin (k + 1))), (support fun e₁ : ℤ =>
          if i r = i₀ then C * seamTerm G f f₂ (β :: a) b (fun j => i (r.succAbove j))
            K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ) + 1) else 0).Finite := fun K' r _ =>
        (finite_support_seamTerm h (β :: a) b (fun j => i (r.succAbove j)) K' (K - K')
          fun e₁ => e - e₁ - (k + 1 : ℕ) + 1).subset fun e₁ he => by
            simp only [mem_support] at he ⊢
            exact fun h0 => he (by rw [h0, mul_zero, ite_self])
      rw [show (∑ r, if i r = i₀ then g (fun j => i (r.succAbove j)) else 0) =
          ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ, ∑ r, if i r = i₀ then
            C * seamTerm G f f₂ (β :: a) b (fun j => i (r.succAbove j))
              K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ) + 1) else 0 by
        rw [Finset.sum_congr rfl fun K' _ => finsum_sum_comm _ _ (hc K'), Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr
        · rfl
        · simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K' _ => ?_
      rw [finsum_congr fun e₁ => hT i K' (K - K') e₁ (e - e₁ - (k + 1 : ℕ)), finsum_add_distrib
        (((finite_support_seamTerm h' a b i K' (K - K') fun e₁ => e - e₁ - (k + 1 : ℕ)).union
          ((Finset.univ : Finset (Fin b.length)).finite_toSet.biUnion fun j _ =>
            (finite_support_seamTerm h a (b.eraseIdx j) i K' (K - K')
              fun e₁ => e - e₁ - (k + 1 : ℕ) + 1))).subset fun e₁ he => ?_)
        (((Finset.univ : Finset (Fin (k + 1))).finite_toSet.biUnion fun r hr => hc K' r hr).subset
          (Finset.support_sum _ _)), hsplit i K']
      by_contra h0
      simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at h0
      refine he ?_
      dsimp only
      rw [h0.1, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun j _ => by
        rw [h0.2 j (Finset.mem_univ j), mul_zero]
    simp only [inner, hi, Finset.sum_add_distrib]
    rw [sum_ite_succAbove k i₀ g, nsmul_eq_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp only [Finset.mul_sum]) ?_) ?_
    · simp only [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    · simp only [g, Finset.mul_sum]
      rw [Nat.cast_succ (R := ℂ)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K' _ => ?_
      rw [← mul_finsum, ← mul_assoc]
      refine congrArg (fun t : ℂ => (k + 1 : ℂ) * C * t) (finsum_congr fun e₁ => ?_)
      congr 1
      push_cast
      ring
  -- the sum over the numbers of pairs
  have hpre : ∀ k : ℕ, ν ^ (k + 1) / ((k + 1).factorial : ℂ) * (k + 1) =
      ν * (ν ^ k / (k.factorial : ℂ)) := fun k => by
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    field_simp
  show ∑ k ∈ Finset.range (M + 1 + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂ a (x :: b) i K' (K - K')) e =
    zs * ∑ k ∈ Finset.range (M + 1 + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂' a b i K' (K - K')) e +
    (∑ j, zc j * ∑ k ∈ Finset.range (M + 1 + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K')) (e + 1)) +
    ν * C * ∑ k ∈ Finset.range (M + 1), ν ^ k / (k.factorial : ℂ) *
      inner k (fun i K' => seamTerm G f f₂ (β :: a) b i K' (K - K')) e
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin b.length), ← Finset.sum_add_distrib,
    Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' (fun k => zs * (ν ^ k /
      (k.factorial : ℂ) * inner k (fun i K' => seamTerm G f f₂' a b i K' (K - K')) e) +
      ∑ j, zc j * (ν ^ k / (k.factorial : ℂ) *
        inner k (fun i K' => seamTerm G f f₂ a (b.eraseIdx j) i K' (K - K')) (e + 1))) (M + 1),
    add_right_comm, ← Finset.sum_add_distrib, hk₀]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
  · rw [hk k, mul_add, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_left_comm _ _ _) ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · linear_combination (C * inner k (fun i K' => seamTerm G f f₂ (β :: a) b i K' (K - K')) e) *
        hpre k
  · rw [mul_add]
    exact congrArg₂ (· + ·) (mul_left_comm _ _ _)
      ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _))

end Contraction

end QuantisationTheory.BVBFV

end
