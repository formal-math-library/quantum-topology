/-
Uniform bounds on the lowest eigenfunctions between converging connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetProduct
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.TwistedMinimum
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit

/-!
# The lowest eigenfunctions of converging connections

If connections converge to `B` in every order, the lowest eigenfunctions between `B` and them are
bounded in every order: their first jets solve the system of `B` up to products with the
differences of the connections, which are absorbed.  So their twisted derivatives tend to zero
uniformly and their squared lengths to the inverse of the volume.

* `FarTopology.InstantonClosed.exists_jetNorm_firstJet_le`: the bounds in every order.
* `FarTopology.InstantonClosed.eventually_exists_intertwine`: almost unitary eigenfunctions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory Module InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] [ConnectedSpace M] in
/-- The square mean of a vector of quaternions is at most the sum over its components. -/
theorem meanNorm_le_sum_apply {p : M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ p) :
    meanNorm e.toFun p ≤ ∑ k, meanNorm e.toFun (fun x => p x k) := by
  let ι : Fin 4 → ℍ[ℝ] →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) := fun k =>
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) k)
  have hs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞
      fun x => ι k (p x k) := fun k =>
    (ι k).contMDiff.comp ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp hp)
  have hsum : (∑ k, fun x => ι k (p x k)) = p := funext fun x => by
    ext j : 1
    simp [ι, Fin.sum_univ_four]
    fin_cases j <;> simp
  conv_lhs => rw [← hsum]
  refine (jetNorm_sum_le e.isFrame 0 _ hs).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (meanNorm_le_mul e.isFrame
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).continuous.comp
    hp.continuous) zero_le_one fun x => le_of_eq ?_).trans_eq (one_mul _)
  rw [one_mul]
  exact (PiLp.norm_single 2 (fun _ : Fin 4 => ℍ[ℝ]) k (p x k))

/-- A product with a factor bounded in every order is absorbed. -/
theorem exists_jetNorm_mul_le {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (β : V →L[ℝ] V' →L[ℝ] W) (k : ℕ) (R S : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ f : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
      ∀ g : M → V', ContMDiff (𝓡 3) 𝓘(ℝ, V') ∞ g →
        jetNorm e.toFun (max k 2) f ≤ R → jetNorm e.toFun k g ≤ S →
        jetNorm e.toFun k (fun x => β (f x) (g x)) ≤
          a + b * jetNorm e.toFun (k + 1) g ^ (3 / 4 : ℝ) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨C, hC0, hC⟩ := exists_norm_le_jetNorm (V := V) e.isFrame hE
    refine ⟨‖β‖ * (C * |R|) * |S|, 0, by positivity, le_rfl, fun f hf g hg hR hS => ?_⟩
    rw [zero_mul, add_zero]
    refine (meanNorm_bilin_le_sup e.isFrame β hg.continuous (fun x => (hC f hf x).trans
      (mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R)) hC0)) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (hS.trans (le_abs_self S)) (by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le_interp (e := e.toFun) e.isFrame hE β hk
  refine ⟨C * (|R| * |S|), C * (|R| * |S| ^ (1 / 4 : ℝ)), by positivity, by positivity,
    fun f hf g hg hR hS => (hC f hf g hg).trans ?_⟩
  rw [mul_assoc C (|R| * |S| ^ (1 / 4 : ℝ)), ← mul_add, mul_assoc |R|, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    ((jetNorm_mono (le_max_left k 2) f).trans (hR.trans (le_abs_self R)))
    (add_le_add (hS.trans (le_abs_self S)) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (jetNorm_nonneg _ _) (hS.trans (le_abs_self S)) (by norm_num))
      (Real.rpow_nonneg (jetNorm_nonneg _ _) _)))
    (add_nonneg (jetNorm_nonneg _ _) (mul_nonneg (Real.rpow_nonneg (jetNorm_nonneg _ _) _)
      (Real.rpow_nonneg (jetNorm_nonneg _ _) _))) (abs_nonneg R)) hC0

variable {A B : Form M}

/-- The differences of the coefficients of the twisted Laplacian are bounded by those of the
connections. -/
theorem exists_jetNorm_squareTerm_sub_le (hB : IsConnection B) (R : ℕ → ℝ) {k : ℕ}
    (hk : 2 ≤ k) : ∃ C : ℝ, ∀ A : Form M, IsConnection A →
      (∀ m a, jetNorm e.toFun m (B a - A a) ≤ R m) → ∀ a,
        jetNorm e.toFun k (squareTerm e B (-1) a - squareTerm e A (-1) a) ≤ C := by
  have he := e.isFrame
  have hdiv : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.frameDivergence e.isFrame a) := fun a =>
    contMDiff_finsetSum fun j _ => Manifold.contMDiff_structureFunction e.isFrame j a j
  let μ := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le (e := e.toFun) he finrank_euclideanSpace_fin μ k hk
  choose Cd hCd0 hCd using fun a => exists_jetNorm_clm_le he k
    ((hdiv a).smul (contMDiff_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])))
  choose Cl hCl0 hCl using fun a => exists_jetNorm_clm_le he k
    (Z := fun x => μ (B a x)) (μ.contMDiff.comp (hB a).1)
  choose Cr hCr0 hCr using fun a => exists_jetNorm_clm_le he k
    (Z := fun x => μ.flip (B a x)) (μ.flip.contMDiff.comp (hB a).1)
  set T : ℝ := max (R k) 0
  refine ⟨R (k + 1) + (∑ a, (Cd a + Cl a + Cr a) * T) + P * (T * T),
    fun A hA hR a => ?_⟩
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B a - A a) := (hB a).1.sub (hA a).1
  set D := B a - A a with hDdef
  have hDk : jetNorm e.toFun k D ≤ T := (hR k a).trans (le_max_left _ _)
  have heq : squareTerm e B (-1) a - squareTerm e A (-1) a = (e.deriv a D +
      fun x => (Manifold.frameDivergence e.isFrame a x • ContinuousLinearMap.id ℝ ℍ[ℝ]) (D x)) +
      ((fun x => μ (D x) (D x)) - ((fun x => μ (B a x) (D x)) + fun x => μ.flip (B a x) (D x))) :=
    funext fun x => by
      have hd : e.deriv a D x + e.deriv a (A a) x = e.deriv a (B a) x := by
        have h := e.deriv_fun_add a (x := x) (hD.mdifferentiableAt (by simp))
          ((hA a).1.mdifferentiableAt (by simp))
        rw [funext fun y => show D y + A a y = B a y by simp [hDdef]] at h
        exact h.symm
      simp only [Pi.sub_apply, Pi.add_apply, squareTerm, μ, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.flip_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        neg_one_smul, eq_sub_of_add_eq hd]
      rw [show D x = B a x - A a x from rfl, smul_sub, mul_sub, sub_mul, sub_mul, mul_sub]
      abel
  have hm1 := Manifold.contMDiff_bilin (n := ∞) μ hD hD
  have hm2 := Manifold.contMDiff_bilin (n := ∞) μ (hB a).1 hD
  have hm3 := Manifold.contMDiff_bilin (n := ∞) μ.flip (hB a).1 hD
  have hd1 := e.contMDiff_deriv a hD
  have hd2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => (Manifold.frameDivergence e.isFrame a x • ContinuousLinearMap.id ℝ ℍ[ℝ]) (D x) :=
    (hdiv a).smul hD
  rw [heq]
  have h9 := jetNorm_add_le (e := e.toFun) he k (u := e.deriv a D +
      fun x => (Manifold.frameDivergence e.isFrame a x • ContinuousLinearMap.id ℝ ℍ[ℝ]) (D x))
    (v := (fun x => μ (D x) (D x)) - ((fun x => μ (B a x) (D x)) + fun x => μ.flip (B a x) (D x)))
    (hd1.add hd2) (hm1.sub (hm2.add hm3))
  have h1 : jetNorm e.toFun k (e.deriv a D) ≤ R (k + 1) :=
    (jetNorm_frameDeriv_le k D a).trans (hR _ a)
  have h2 : jetNorm e.toFun k
      (fun x => (Manifold.frameDivergence e.isFrame a x • ContinuousLinearMap.id ℝ ℍ[ℝ]) (D x)) ≤
        Cd a * T := (hCd a D hD).trans (mul_le_mul_of_nonneg_left hDk (hCd0 a))
  have h3 := (hP D hD D hD).trans (mul_le_mul_of_nonneg_left (mul_le_mul hDk hDk
    (jetNorm_nonneg _ _) (le_max_right _ _)) hP0)
  have h4 := (hCl a D hD).trans (mul_le_mul_of_nonneg_left hDk (hCl0 a))
  have h5 := (hCr a D hD).trans (mul_le_mul_of_nonneg_left hDk (hCr0 a))
  have hsum : (Cd a + Cl a + Cr a) * T ≤ ∑ b, (Cd b + Cl b + Cr b) * T :=
    Finset.single_le_sum (f := fun b => (Cd b + Cl b + Cr b) * T) (fun b _ => mul_nonneg
      (add_nonneg (add_nonneg (hCd0 b) (hCl0 b)) (hCr0 b)) (le_max_right _ _)) (Finset.mem_univ a)
  have h6 := jetNorm_add_le he k hd1 hd2
  have h7 := jetNorm_sub_le he k hm1 (hm2.add hm3)
  have h8 := jetNorm_add_le he k hm2 hm3
  linarith

/-- What the first jet of an eigenfunction leaves in the system of the limit. -/
def eigenDefect (e : OrientedFrame o) (B A : Form M) (l : ℝ) (g : M → ℍ[ℝ]) : M → ℍ[ℝ] :=
  (∑ a, fun x => e.deriv a g x * (B a x - A a x) + e.deriv a g x * (B a x - A a x) +
    g x * (squareTerm e B (-1) a - squareTerm e A (-1) a) x +
    (B a x * (g x * (B a x - A a x)) + B a x * (g x * (B a x - A a x)))) + l • g

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The system of the limit on the first jet of an eigenfunction. -/
theorem systemApply_eigenOrder_self (hB : IsConnection B) (hA : IsConnection A) {l : ℝ}
    {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (heq : ∀ x, intertwineCoderiv e B A (intertwineDeriv e B A g) x = l • g x) :
    systemApply hessianSymbol (eigenOrder e B B 0) e.toFun (firstJet e g) =
      pairVec (eigenDefect e B A l g, 0) := by
  have h := systemApply_firstJet (e := e) hB hA l hg
  funext x
  have hx := congrFun h x
  simp only [systemApply] at hx ⊢
  rw [eq_sub_of_add_eq hx]
  ext k : 1
  fin_cases k <;>
    simp [eigenOrder, eigenDefect, firstJet, pairVec, heq x, Fin.sum_univ_three, mul_sub,
      mul_assoc]
  abel

/-- **The first jets of the eigenfunctions are bounded in every order**, when the connections are
near `B` in every order. -/
theorem exists_jetNorm_firstJet_le (hB : IsConnection B) (R : ℕ → ℝ) (L : ℝ) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ (A : Form M) (l : ℝ) (g : M → ℍ[ℝ]), IsConnection A →
      (∀ m a, jetNorm e.toFun m (B a - A a) ≤ R m) → |l| ≤ L →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g → meanNorm e.toFun (firstJet e g) ≤ L →
      (∀ x, intertwineCoderiv e B A (intertwineDeriv e B A g) x = l • g x) →
        jetNorm e.toFun k (firstJet e g) ≤ C
  | 0 => ⟨L, fun _ _ _ _ _ _ _ h _ => h⟩
  | k + 1 => by
    obtain ⟨S, hS⟩ := exists_jetNorm_firstJet_le hB R L k
    have he := e.isFrame
    obtain ⟨W, hW⟩ := exists_jetNorm_squareTerm_sub_le (e := e) hB R (le_max_right k 2)
    obtain ⟨E, hE0, hE⟩ := jetNorm_succ_le_of_diracType he inner_hessianSymbol
      hessianSymbol_clifford (contMDiff_eigenOrder (e := e) hB hB 0) k
    let μ := ContinuousLinearMap.mul ℝ ℍ[ℝ]
    choose Cl hCl0 hCl using fun a => exists_jetNorm_clm_le he k
      (Z := fun x => μ (B a x)) (μ.contMDiff.comp (hB a).1)
    set pr : Fin 4 → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
      fun j => PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j
    set Pn : ℝ := ∑ j, ‖pr j‖
    have hPn : 0 ≤ Pn := Finset.sum_nonneg fun j _ => (pr j).opNorm_nonneg
    obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := exists_jetNorm_mul_le (e := e) μ.flip k
      (max (R (max k 2)) W) (Pn * |S|)
    let inj : ℍ[ℝ] →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
        (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) 0)
    set c : ℝ := ∑ a : Fin 3, (3 + 2 * Cl a)
    have hc : 0 ≤ c := Finset.sum_nonneg fun a _ => by linarith [hCl0 a]
    refine ⟨4 * (E * (‖inj‖ * (c * a₁ + |L| * (Pn * |S|)) + |S|)) +
      (E * (‖inj‖ * (c * b₁ * Pn ^ (3 / 4 : ℝ)))) ^ 4,
      fun A l g hA hR hl hg hgL heq => ?_⟩
    have hp := contMDiff_firstJet (e := e) hg
    have hpS : jetNorm e.toFun k (firstJet e g) ≤ |S| :=
      (hS A l g hA hR hl hg hgL heq).trans (le_abs_self S)
    set X := jetNorm e.toFun (k + 1) (firstJet e g)
    have hcomp : ∀ j m, jetNorm e.toFun m (fun x => firstJet e g x j) ≤
        Pn * jetNorm e.toFun m (firstJet e g) := fun j m =>
      (jetNorm_clm_le he (pr j) m hp).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ‖pr i‖) (fun i _ => (pr i).opNorm_nonneg)
          (Finset.mem_univ j)) (jetNorm_nonneg _ _))
    have hgd : ∀ m, jetNorm e.toFun m g ≤ Pn * jetNorm e.toFun m (firstJet e g) ∧
        ∀ a, jetNorm e.toFun m (e.deriv a g) ≤ Pn * jetNorm e.toFun m (firstJet e g) := fun m =>
      ⟨le_of_eq_of_le (congrArg _ (funext fun x => ((firstJet_apply g x).1).symm)) (hcomp 0 m),
        fun a => le_of_eq_of_le (congrArg _ (funext fun x => ((firstJet_apply g x).2 a).symm))
          (hcomp a.succ m)⟩
    set Q := a₁ + b₁ * Pn ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) with hQdef
    have hQ : ∀ (f u : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → jetNorm e.toFun (max k 2) f ≤ max (R (max k 2)) W →
        (∀ m, jetNorm e.toFun m u ≤ Pn * jetNorm e.toFun m (firstJet e g)) →
          jetNorm e.toFun k (fun x => u x * f x) ≤ Q := fun f u hf hu hfR hum => by
      refine (h₁ f hf u hu hfR ((hum k).trans (mul_le_mul_of_nonneg_left hpS hPn))).trans ?_
      rw [hQdef, mul_assoc b₁]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb₁)
      rw [← Real.mul_rpow hPn (jetNorm_nonneg _ _)]
      exact Real.rpow_le_rpow (jetNorm_nonneg _ _) (hum (k + 1)) (by norm_num)
    have hQ0 : 0 ≤ Q := add_nonneg ha₁ (mul_nonneg (mul_nonneg hb₁ (Real.rpow_nonneg hPn _))
      (Real.rpow_nonneg (jetNorm_nonneg _ _) _))
    have hmul : ∀ {f u : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * u x :=
      fun hf hu => Manifold.contMDiff_bilin μ hf hu
    have hterm : ∀ a, jetNorm e.toFun k (fun x => e.deriv a g x * (B a x - A a x) +
        e.deriv a g x * (B a x - A a x) +
        g x * (squareTerm e B (-1) a - squareTerm e A (-1) a) x +
        (B a x * (g x * (B a x - A a x)) + B a x * (g x * (B a x - A a x)))) ≤
          (3 + 2 * Cl a) * Q := fun a => by
      have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => B a x - A a x := (hB a).1.sub (hA a).1
      have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (squareTerm e B (-1) a - squareTerm e A (-1) a) :=
        (contMDiff_squareTerm hB _ a).sub (contMDiff_squareTerm hA _ a)
      have hDR : jetNorm e.toFun (max k 2) (fun x => B a x - A a x) ≤ max (R (max k 2)) W :=
        (hR _ a).trans (le_max_left _ _)
      have s1 := hmul (e.contMDiff_deriv a hg) hD
      have s2 := hmul hg hw
      have s3 := hmul hg hD
      have s4 := hmul (hB a).1 s3
      have t1 := hQ _ _ hD (e.contMDiff_deriv a hg) hDR fun m => (hgd m).2 a
      have t2 := hQ _ _ hw hg ((hW A hA hR a).trans (le_max_right _ _)) fun m => (hgd m).1
      have t3 := (hCl a _ s3).trans
        (mul_le_mul_of_nonneg_left (hQ _ _ hD hg hDR fun m => (hgd m).1) (hCl0 a))
      have hfive : ∀ {f₁ f₂ f₃ : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f₁ →
          ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f₂ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f₃ →
          jetNorm e.toFun k (fun x => f₁ x + f₁ x + f₂ x + (f₃ x + f₃ x)) ≤
            jetNorm e.toFun k f₁ + jetNorm e.toFun k f₁ + jetNorm e.toFun k f₂ +
              (jetNorm e.toFun k f₃ + jetNorm e.toFun k f₃) := fun {f₁ f₂ f₃} d₁ d₂ d₃ =>
        (jetNorm_add_le (u := f₁ + f₁ + f₂) (v := f₃ + f₃) he k ((d₁.add d₁).add d₂)
          (d₃.add d₃)).trans (add_le_add ((jetNorm_add_le he k (d₁.add d₁) d₂).trans
            (add_le_add (jetNorm_add_le he k d₁ d₁) le_rfl)) (jetNorm_add_le he k d₃ d₃))
      refine (hfive s1 s2 s4).trans ((add_le_add (add_le_add (add_le_add t1 t1) t2)
        (add_le_add t3 t3)).trans_eq ?_)
      ring
    have hs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => e.deriv a g x * (B a x - A a x) +
        e.deriv a g x * (B a x - A a x) +
        g x * (squareTerm e B (-1) a - squareTerm e A (-1) a) x +
        (B a x * (g x * (B a x - A a x)) + B a x * (g x * (B a x - A a x))) := fun a =>
      ((((hmul (e.contMDiff_deriv a hg) ((hB a).1.sub (hA a).1)).add
        (hmul (e.contMDiff_deriv a hg) ((hB a).1.sub (hA a).1))).add
        (hmul hg ((contMDiff_squareTerm hB _ a).sub (contMDiff_squareTerm hA _ a)))).add
        ((hmul (hB a).1 (hmul hg ((hB a).1.sub (hA a).1))).add
          (hmul (hB a).1 (hmul hg ((hB a).1.sub (hA a).1)))))
    have hlg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (l • g) :=
      (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := l)).smul hg
    have hsum : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ a, fun x => e.deriv a g x * (B a x - A a x) +
        e.deriv a g x * (B a x - A a x) +
        g x * (squareTerm e B (-1) a - squareTerm e A (-1) a) x +
        (B a x * (g x * (B a x - A a x)) + B a x * (g x * (B a x - A a x)))) :=
      Finset.sum_induction _ (ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞) (fun _ _ hu hv => hu.add hv)
        contMDiff_const fun a _ => hs a
    have hdef : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (eigenDefect e B A l g) := hsum.add hlg
    have hF : jetNorm e.toFun k (eigenDefect e B A l g) ≤ c * Q + |L| * (Pn * |S|) := by
      rw [eigenDefect]
      refine (jetNorm_add_le he k hsum hlg).trans (add_le_add ?_ ?_)
      · rw [Finset.sum_mul]
        exact (jetNorm_sum_le he k _ hs).trans (Finset.sum_le_sum fun a _ => hterm a)
      · rw [jetNorm_const_smul l k hg he]
        exact mul_le_mul (hl.trans (le_abs_self L))
          (((hgd k).1).trans (mul_le_mul_of_nonneg_left hpS hPn)) (jetNorm_nonneg _ _)
          (abs_nonneg L)
    have hinj : pairVec (eigenDefect e B A l g, 0) = fun x => inj (eigenDefect e B A l g x) :=
      funext fun x => by
        ext j : 1
        fin_cases j <;> simp [inj, pairVec]
    have hX := hE _ hp
    rw [systemApply_eigenOrder_self hB hA hg heq, hinj] at hX
    refine le_of_le_add_mul_rpow (jetNorm_nonneg _ _) (by positivity) (hX.trans ?_)
    refine (mul_le_mul_of_nonneg_left (add_le_add ((jetNorm_clm_le he inj k hdef).trans
      (mul_le_mul_of_nonneg_left hF (norm_nonneg inj))) hpS) hE0).trans_eq ?_
    rw [hQdef]
    ring

omit [ConnectedSpace M] in
/-- The squared square mean of the twisted derivative of a unit eigenfunction is the eigenvalue. -/
theorem sum_meanNorm_intertwineDeriv_sq (hB : IsConnection B) (hA : IsConnection A) {l : ℝ}
    {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (h1 : ∫ x, ‖g x‖ ^ 2 ∂Manifold.frameVolume e.toFun = 1)
    (heq : ∀ x, intertwineCoderiv e B A (intertwineDeriv e B A g) x = l • g x) :
    ∑ a, meanNorm e.toFun (intertwineDeriv e B A g a) ^ 2 = l := by
  have hs := fun a => contMDiff_intertwineDeriv (e := e) hB hA hg a
  simp only [meanNorm_sq e.isFrame (hs _).continuous]
  rw [← integral_finsetSum _ fun a _ => integrable_of_continuous e.isFrame
    ((hs a).continuous.norm.fun_pow 2)]
  simp only [← real_inner_self_eq_norm_sq]
  rw [integral_inner_intertwineDeriv hB hA hg fun a => hs a]
  simp [heq, real_inner_smul_right, integral_const_mul, h1]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The derivative of the squared length sees the twisted derivative only. -/
theorem frameDeriv_normSq_eq (hB : IsConnection B) (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (a : Fin 3) (x : M) :
    Manifold.frameDeriv e.toFun a (fun y => ⟪g y, g y⟫) x =
      2 * ⟪intertwineDeriv e B A g a x, g x⟫ := by
  have hd := hg.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have h : Manifold.frameDeriv e.toFun a (fun y => ⟪g y, g y⟫) x =
      ⟪e.deriv a g x, g x⟫ + ⟪g x, e.deriv a g x⟫ :=
    Manifold.frameDeriv_fun_bilin e.toFun a (innerSL ℝ (E := ℍ[ℝ])) hd hd
  have h1 : ⟪B a x * g x, g x⟫ = 0 := by simp [Quaternion.inner_def, (hB a).2 x]; ring
  have h2 : ⟪g x * A a x, g x⟫ = 0 := by simp [Quaternion.inner_def, (hA a).2 x]; ring
  rw [h, real_inner_comm (e.deriv a g x), intertwineDeriv, inner_add_left, inner_sub_left, h1, h2]
  ring

/-- **Almost unitary eigenfunctions**: along connections tending to `B` in every order there are
eigenfunctions whose twisted derivatives tend to zero uniformly and whose squared lengths tend
uniformly to the inverse of the volume. -/
theorem eventually_exists_intertwine (hB : IsConnection B) {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n))
    (hlim : ∀ m a, Tendsto (fun n => jetNorm e.toFun m (A n a - B a)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (l : ℝ) (g : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      (∀ x, intertwineCoderiv e B (A n) (intertwineDeriv e B (A n) g) x = l • g x) ∧
      (∀ a x, ‖intertwineDeriv e B (A n) g a x‖ ≤ ε) ∧
      ∀ x, |‖g x‖ ^ 2 - (∫ _x : M, (1 : ℝ) ∂Manifold.frameVolume e.toFun)⁻¹| ≤ ε := by
  have he := e.isFrame
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set V : ℝ := ∫ _x : M, (1 : ℝ) ∂Manifold.frameVolume e.toFun
  have hV : 0 < V := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => zero_le_one) fun h0 => ?_
    have h := ((continuous_const (y := (1 : ℝ))).ae_eq_iff_eq (Manifold.frameVolume e.toFun)
      continuous_const).1 ((integral_eq_zero_iff_of_nonneg (fun _ => zero_le_one)
        (hint continuous_const)).1 h0.symm)
    exact one_ne_zero (congrFun h (Classical.arbitrary M))
  have hconst : ∀ c : ℝ, ∫ _x : M, c ∂Manifold.frameVolume e.toFun = c * V := fun c => by
    rw [show c * V = ∫ _x : M, c * 1 ∂Manifold.frameVolume e.toFun from
      (integral_const_mul c _).symm]
    simp only [mul_one]
  choose l g hl0 hg hg1 hlV heq using fun n => exists_intertwine_minimiser (e := e) hB (hA n)
  -- the differences are bounded in every order
  have hneg : ∀ m a n,
      jetNorm e.toFun m (B a - A n a) = jetNorm e.toFun m (A n a - B a) := fun m a n => by
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A n a - B a) := (hA n a).1.sub (hB a).1
    rw [← neg_sub (A n a) (B a), ← neg_one_smul ℝ (A n a - B a),
      jetNorm_const_smul _ m hd he, abs_neg, abs_one, one_mul]
  choose R₁ hR₁ using fun m a => (hlim m a).bddAbove_range
  set R : ℕ → ℝ := fun m => ∑ a, max (R₁ m a) 0
  have hR : ∀ n m a, jetNorm e.toFun m (B a - A n a) ≤ R m := fun n m a => by
    rw [hneg]
    exact ((hR₁ m a ⟨n, rfl⟩).trans (le_max_left _ 0)).trans
      (Finset.single_le_sum (f := fun b => max (R₁ m b) 0) (fun b _ => le_max_right _ _)
        (Finset.mem_univ a))
  have hsq : ∀ n, ∫ x, ∑ a, ‖B a x - A n a x‖ ^ 2 ∂Manifold.frameVolume e.toFun =
      ∑ a, meanNorm e.toFun (B a - A n a) ^ 2 := fun n => by
    rw [integral_finsetSum _ fun a _ =>
      hint (((hB a).1.continuous.fun_sub (hA n a).1.continuous).norm.fun_pow 2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [meanNorm_sq he ((hB a).1.continuous.sub (hA n a).1.continuous)]
    rfl
  have hl : Tendsto l atTop (𝓝 0) := by
    refine squeeze_zero hl0 (fun n => (le_div_iff₀ hV).2 (hlV n)) ?_
    simp only [hsq]
    have h : ∀ a, Tendsto (fun n => meanNorm e.toFun (B a - A n a) ^ 2) atTop (𝓝 0) := fun a => by
      have h := (hlim 0 a).pow 2
      simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ← hneg 0 a] at h
      exact h
    simpa using (tendsto_finsetSum _ fun a (_ : a ∈ Finset.univ) => h a).div_const V
  obtain ⟨L₀, hL₀⟩ := hl.bddAbove_range
  have hlL : ∀ n, l n ≤ L₀ := fun n => hL₀ ⟨n, rfl⟩
  obtain ⟨Rb, hRb0, hBR⟩ := hB.exists_norm_le
  obtain ⟨S2, hS20, hS2⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) (e := e.toFun) he hE
  have hgn : ∀ n, meanNorm e.toFun (g n) = 1 := fun n =>
    (pow_left_inj₀ (show 0 ≤ meanNorm e.toFun (g n) from ENNReal.toReal_nonneg) zero_le_one
      two_ne_zero).1 (by rw [one_pow, ← hg1 n, meanNorm_sq he (hg n).continuous])
  have hd2 : ∀ n a, meanNorm e.toFun (intertwineDeriv e B (A n) (g n) a) ≤ Real.sqrt (l n) :=
    fun n a => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← sum_meanNorm_intertwineDeriv_sq hB (hA n) (hg n) (hg1 n) (heq n)]
    exact Finset.single_le_sum (f := fun b => meanNorm e.toFun _ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  set L : ℝ := max L₀ (1 + 3 * (Real.sqrt L₀ + (2 * Rb + S2 * R 2)))
  have hgL : ∀ n, meanNorm e.toFun (firstJet e (g n)) ≤ L := fun n => by
    refine (meanNorm_le_sum_apply (contMDiff_firstJet (hg n))).trans
      (le_trans ?_ (le_max_right _ _))
    rw [Fin.sum_univ_succ]
    simp only [fun x => (firstJet_apply (e := e) (g n) x).1,
      fun x a => (firstJet_apply (e := e) (g n) x).2 a]
    refine add_le_add (hgn n).le ((Finset.sum_le_sum
      (g := fun _ => Real.sqrt L₀ + (2 * Rb + S2 * R 2)) fun a _ => ?_).trans_eq (by simp; ring))
    have hF : Continuous fun x => -(B a x * g n x - g n x * A n a x) :=
      (((hB a).1.continuous.mul (hg n).continuous).sub
        ((hg n).continuous.mul (hA n a).1.continuous)).neg
    have he' : e.deriv a (g n) = intertwineDeriv e B (A n) (g n) a +
        fun x => -(B a x * g n x - g n x * A n a x) := funext fun x => by
          simp [intertwineDeriv]; abel
    change meanNorm e.toFun (e.deriv a (g n)) ≤ _
    rw [he']
    refine (meanNorm_add_le he (contMDiff_intertwineDeriv hB (hA n) (hg n) a).continuous hF).trans
      (add_le_add ((hd2 n a).trans (Real.sqrt_le_sqrt (hlL n))) ?_)
    have hc : 0 ≤ 2 * Rb + S2 * R 2 := add_nonneg (by linarith)
      (mul_nonneg hS20 ((jetNorm_nonneg _ _).trans (hR n 2 a)))
    refine (meanNorm_le_mul he (hg n).continuous hc fun x => ?_).trans_eq
      (by rw [hgn, mul_one])
    rw [norm_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖g n x‖, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B a - A n a) := (hB a).1.sub (hA n a).1
    have h1 := hS2 _ hd x
    have h2 := mul_le_mul_of_nonneg_left (hR n 2 a) hS20
    have h3 : ‖A n a x‖ ≤ ‖B a x‖ + ‖(B a - A n a) x‖ := by
      simpa using norm_sub_le (B a x) (B a x - A n a x)
    linarith [hBR a x]
  have hpb : ∀ k, ∃ C, ∀ n, jetNorm e.toFun k (firstJet e (g n)) ≤ C := fun k => by
    obtain ⟨C, hC⟩ := exists_jetNorm_firstJet_le (e := e) hB R L k
    exact ⟨C, fun n => hC (A n) (l n) (g n) (hA n) (hR n)
      (by rw [abs_of_nonneg (hl0 n)]; exact (hlL n).trans (le_max_left _ _)) (hg n) (hgL n) (heq n)⟩
  -- the twisted derivatives tend to zero in every order
  let μ := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  have hgb : ∀ k, ∃ C, ∀ n, jetNorm e.toFun k (g n) ≤ C ∧
      ∀ a, jetNorm e.toFun k (e.deriv a (g n)) ≤ C := fun k => by
    obtain ⟨C, hC⟩ := hpb k
    let pr : Fin 4 → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
      fun j => PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j
    have h : ∀ n j, jetNorm e.toFun k (fun x => firstJet e (g n) x j) ≤ (∑ i, ‖pr i‖) * C :=
      fun n j => ((jetNorm_clm_le he (pr j) k (contMDiff_firstJet (hg n))).trans
        (mul_le_mul_of_nonneg_left (hC n) (pr j).opNorm_nonneg)).trans
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖pr i‖)
            (fun i _ => (pr i).opNorm_nonneg) (Finset.mem_univ j))
            ((jetNorm_nonneg _ _).trans (hC n)))
    exact ⟨(∑ i, ‖pr i‖) * C, fun n =>
      ⟨le_of_eq_of_le (congrArg _ (funext fun x => ((firstJet_apply (g n) x).1).symm)) (h n 0),
        fun a => le_of_eq_of_le (congrArg _ (funext fun x => ((firstJet_apply (g n) x).2 a).symm))
          (h n a.succ)⟩⟩
  have hdb : ∀ a k, ∃ C, ∀ n, jetNorm e.toFun k (intertwineDeriv e B (A n) (g n) a) ≤ C := by
    intro a k
    set K := max k 2
    obtain ⟨C, hC⟩ := hgb K
    obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le (e := e.toFun) he hE μ K (le_max_right _ _)
    refine ⟨C + (P * (jetNorm e.toFun K (B a) * C) + P * (C * (jetNorm e.toFun K (B a) + R K))),
      fun n => (jetNorm_mono (le_max_left k 2) _).trans ?_⟩
    have h1 := Manifold.contMDiff_bilin (n := ∞) μ (hB a).1 (hg n)
    have h2 := Manifold.contMDiff_bilin (n := ∞) μ (hg n) (hA n a).1
    have hC0 : 0 ≤ C := (jetNorm_nonneg _ _).trans (hC n).1
    have hAK : jetNorm e.toFun K (A n a) ≤ jetNorm e.toFun K (B a) + R K := by
      have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B a - A n a) := (hB a).1.sub (hA n a).1
      have h := jetNorm_sub_le he K (hB a).1 hd
      rw [sub_sub_cancel] at h
      linarith [hR n K a]
    refine (jetNorm_add_le he K (e.contMDiff_deriv a (hg n)) (h1.sub h2)).trans
      (add_le_add ((hC n).2 a) ((jetNorm_sub_le he K h1 h2).trans (add_le_add ?_ ?_)))
    · exact (hP _ (hB a).1 _ (hg n)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC n).1 (jetNorm_nonneg _ _)) hP0)
    · exact (hP _ (hg n) _ (hA n a).1).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hC n).1 hAK (jetNorm_nonneg _ _) hC0) hP0)
  have hdt : ∀ a, Tendsto (fun n => S2 * jetNorm e.toFun 2 (intertwineDeriv e B (A n) (g n) a))
      atTop (𝓝 0) := fun a => by
    have h := tendsto_jetNorm_of_bounded he
      (fun n => contMDiff_intertwineDeriv hB (hA n) (hg n) a) (hdb a)
      (squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => hd2 n a) (by simpa using hl.sqrt)) 2
    simpa using h.const_mul S2
  obtain ⟨G, hG⟩ := hgb 2
  obtain ⟨C4, hC40, hC4⟩ := exists_norm_sub_le_four (V := ℝ) (e := e.toFun) he hE
  set K : ℝ := C4 * (2 * (|S2 * G| + 1) * (3 * V + 1))
  set δ : ℝ := ε / (K + 1)
  have hK : 0 ≤ K := by positivity
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ n in atTop, ∀ a,
      S2 * jetNorm e.toFun 2 (intertwineDeriv e B (A n) (g n) a) ≤ δ :=
    eventually_all.2 fun a => (hdt a).eventually (ge_mem_nhds hδ)
  filter_upwards [hev] with n hn
  have hsup : ∀ a x, ‖intertwineDeriv e B (A n) (g n) a x‖ ≤ δ := fun a x =>
    (hS2 _ (contMDiff_intertwineDeriv hB (hA n) (hg n) a) x).trans (hn a)
  refine ⟨l n, g n, hg n, heq n, fun a x => (hsup a x).trans
    ((div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right hε.le (by linarith))), fun x => ?_⟩
  set f : M → ℝ := fun y => ⟪g n y, g n y⟫
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_inner (hg n) (hg n)
  have hgsup : ∀ y, ‖g n y‖ ≤ |S2 * G| + 1 := fun y =>
    ((hS2 _ (hg n) y).trans ((mul_le_mul_of_nonneg_left (hG n).1 hS20).trans (le_abs_self _))).trans
      (le_add_of_nonneg_right zero_le_one)
  set T : ℝ := 2 * (|S2 * G| + 1) * δ
  have hT : 0 ≤ T := by positivity
  have hfd : ∀ y, derivFour e.toFun f y ≤ 3 * T ^ 4 := fun y => by
    refine (Finset.sum_le_sum (g := fun _ => T ^ 4) fun a _ => ?_).trans_eq (by simp)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    rw [Real.norm_eq_abs, frameDeriv_normSq_eq hB (hA n) (hg n), abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hsup a y) (hgsup y) (norm_nonneg _) hδ.le)) zero_le_two).trans_eq ?_
    simp only [T]
    ring
  have hosc : ∀ y z, ‖f y - f z‖ ≤ C4 * (T * (3 * V + 1)) := fun y z => by
    refine (hC4 f (hf.of_le (by simp)) y z).trans (mul_le_mul_of_nonneg_left ?_ hC40)
    have h4 : ∫ w, derivFour e.toFun f w ∂Manifold.frameVolume e.toFun ≤
        (T * (3 * V + 1)) ^ (4 : ℕ) := by
      refine (integral_mono (hint (continuous_derivFour he (hf.of_le (by simp))))
        (hint continuous_const) hfd).trans ?_
      rw [hconst, mul_comm (3 : ℝ), mul_assoc, mul_pow T (3 * V + 1)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hT 4)
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_self_pow₀ (by linarith) (by norm_num))
    refine (Real.rpow_le_rpow (integral_nonneg (derivFour_nonneg f)) h4 (by norm_num)).trans_eq ?_
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  have hfx : ‖g n x‖ ^ 2 = f x := (real_inner_self_eq_norm_sq _).symm
  have hfi : ∫ y, f y ∂Manifold.frameVolume e.toFun = 1 := by
    simp only [f, real_inner_self_eq_norm_sq, hg1 n]
  have hdiff : |f x * V - 1| ≤ C4 * (T * (3 * V + 1)) * V := by
    have h1 : f x * V - 1 = ∫ y, (f x - f y) ∂Manifold.frameVolume e.toFun := by
      rw [integral_sub (hint continuous_const) (hint hf.continuous), hfi, hconst]
    rw [h1, ← hconst (C4 * (T * (3 * V + 1))), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hint continuous_const) (ae_of_all _ fun y => hosc x y)
  rw [hfx, show f x - V⁻¹ = (f x * V - 1) * V⁻¹ by field_simp, abs_mul,
    abs_of_pos (inv_pos.2 hV), mul_inv_le_iff₀ hV]
  refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ hV.le)
  have : C4 * (T * (3 * V + 1)) = K * δ := by simp only [T, K]; ring
  rw [this, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end FarTopology.InstantonClosed

end
