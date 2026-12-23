/-
The pushforwards of the sheaves in a crossing on top of a cap.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.BubbleTwistPushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CurlLocus
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransitionPair

/-!
# The pushforwards of the sheaves in a crossing on top of a cap

On the lines of the locus of the composite `E_i` and `E_{i+1}^∨` of the middle chain change by `t`
and `-t`, the coordinate of the second chart, and bundles of the outer chains by one.  A bundle
changing by `t ^ e` has no cohomology along the lines in positive degrees if `e ≤ 1`, none in
degree zero if `1 ≤ e`, and so none at all if `e = 1`.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.IsCurlPower`, `KernelCalculus.CautisKamnitzer.HasCurlDegree`
* `KernelCalculus.CautisKamnitzer.exists_curlTransitions`
* `KernelCalculus.CautisKamnitzer.isZero_homology_pushforwardSnd_curl_of_pos`,
  `CautisKamnitzer.isZero_homology_pushforwardSnd_curl_zero`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

open scoped TensorProduct

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} {P R : Type} [Preorder P] [Preorder R]
  {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram R}

/-- The last factor through the last two is the last of the two outer ones. -/
theorem Map.proj₂₃_comp_snd :
    (Map.proj₂₃ X Y Z).comp (Map.snd Y Z) = (Map.snd Y (X.prod Z)).comp (Map.snd X Z) := by
  show Map.mk _ _ _ _ _ = Map.mk _ _ _ _ _
  congr 1
  funext U
  exact Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain Algebra.TensorProduct Subquotient

variable {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- Restriction along the middle factor fixes the functions of the outer ones. -/
theorem res_curlDiagram_fst {U U' : ChartSet (n + 2)} {V : ChartSet n × ChartSet (n + 2)}
    (h : ((U, V) : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))) ≤ (U', V))
    (x : (curlDiagram hn hn' d w).ring (U, V)) :
    (curlDiagram hn hn' d w).res h x = Algebra.TensorProduct.map (chartRes hn h.1)
      (AlgHom.id ℂ (chartOverlap hn' V.1 ⊗[ℂ] chartOverlap hn V.2)) x := by
  rw [show AlgHom.id ℂ (chartOverlap hn' V.1 ⊗[ℂ] chartOverlap hn V.2) =
      Algebra.TensorProduct.map (chartRes hn' (le_refl V.1)) (chartRes hn (le_refl V.2)) from
    (AlgHom.ext fun x => ((chartDiagram hn' d w).prod (chartDiagram hn d w)).res_self V x).symm]
  rfl

variable [LinearOrder (Fin (n + 2) → Fin 2)] (V : ChartSet n × ChartSet (n + 2))
  {f : Fin 2 → Fin (n + 2) → Fin 2}

/-- The value of a transition at every point with a given coordinate of the second chart is the
multiple by `c` of the power `e` of the coordinate. -/
def IsCurlPower (v : ℕ → Fin 2) (f : Fin 2 → Fin (n + 2) → Fin 2)
    (l : (curlDiagram hn hn' d w).ring (twoOpen f V {0, 1})) (c : ℂ) (e : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (φ : (curlDiagram hn hn' d w).ring (twoOpen f V {0, 1}) →ₐ[ℂ] A) (t : A),
    IsStepCoord v (show (i : ℕ) < N by omega) ((chartChain hn (twoOpen f V {0, 1}).1).map
      (φ.comp includeLeft).toRingHom) t → φ l = algebraMap ℂ A c * t ^ e

variable {V}

/-- Powers multiply. -/
theorem IsCurlPower.mul {v : ℕ → Fin 2}
    {l m : (curlDiagram hn hn' d w).ring (twoOpen f V {0, 1})} {c c' : ℂ} {e e' : ℕ}
    (hl : IsCurlPower hn hn' d w i V v f l c e) (hm : IsCurlPower hn hn' d w i V v f m c' e') :
    IsCurlPower hn hn' d w i V v f (l * m) (c * c') (e + e') := fun A _ _ φ t ht => by
  rw [map_mul, hl A φ t ht, hm A φ t ht, map_mul, pow_add]
  ring

/-- One is the power zero. -/
theorem isCurlPower_one {v : ℕ → Fin 2} : IsCurlPower hn hn' d w i V v f 1 1 0 :=
  fun A _ _ φ t _ => by simp

/-- **The bundles of the middle chain change by `t` and `-t`.** -/
theorem exists_curlTransitions {u : ℕ → Fin 2} {v : Fin 2 → ℕ → Fin 2}
    (hv : ∀ c, IsPairInsertion (i : ℕ) u (v c)) (hne : v 1 i ≠ v 0 i)
    (hfv : ∀ c, f c = fun k : Fin (n + 2) => v c k) :
    ∃ l m, ((lineData hn d w i.castSucc).pullbackSpan (curlFst hn hn' d w)).HasTransition f V l ∧
      ((dualLineData hn d w i.succ).pullbackSpan (curlFst hn hn' d w)).HasTransition f V m ∧
      IsCurlPower hn hn' d w i V (v 1) f l 1 1 ∧ IsCurlPower hn hn' d w i V (v 1) f m (-1) 1 := by
  obtain ⟨c₀, e₀, c₁, e₁, c₀', e₀', c₁', e₁', η₀, η₁, η₀', η₁', h, h', h'', hab⟩ :=
    exists_planeBases_two hn d w i (V.1, V.1) hfv hv hne
  exact ⟨_, _, hasTransition_pullback_fst h.isTrivialisedBy_line h'.isTrivialisedBy_line
      h''.isTrivialisedBy_line,
    hasTransition_pullback_fst h.isTrivialisedBy_dual h'.isTrivialisedBy_dual
      h''.isTrivialisedBy_dual,
    fun A _ _ φ t ht => by
      rw [map_one, one_mul, pow_one]
      exact (hab A (φ.comp ((curlFst hn hn' d w).app (twoOpen f V {0, 1}))) t ht).1,
    fun A _ _ φ t ht => by
      rw [map_neg, map_one, neg_one_mul, pow_one]
      exact (hab A (φ.comp ((curlFst hn hn' d w).app (twoOpen f V {0, 1}))) t ht).2.2⟩

/-- **A bundle of the last chain has the transition one.** -/
theorem hasTransition_curl_last :
    (((lineData hn d w i.castSucc).pullbackSpan (GradedRingDiagram.Map.snd (chartDiagram hn d w)
        (chartDiagram hn d w))).pullbackSpan (curlPair₂ hn hn' d w)).HasTransition f V 1 := by
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i (V.2, V.2)
  rw [pullback_pullback, Map.proj₂₃_comp_snd, ← pullback_pullback]
  exact hasTransition_pullback_snd
    (h.isTrivialisedBy_line.pullback (GradedRingDiagram.Map.snd (chartDiagram hn' d w)
      (chartDiagram hn d w)) (V := V))

variable {κ : Type} [Fintype κ] {S : (curlDiagram hn hn' d w).Subquotient κ}
  {l : (curlDiagram hn hn' d w).ring (twoOpen f V {0, 1})} {c : ℂ} {e : ℕ}

omit [LinearOrder (Fin (n + 2) → Fin 2)] in
/-- The differences of functions along the lines, on any charts of the two words and on both. -/
theorem exists_curlDifferences {u : Fin n → Fin 2} (hu : u ∈ V.1.1) {v : Fin 2 → ℕ → Fin 2}
    (hv : ∀ c, IsPairInsertion (i : ℕ) (extendWord u) (v c)) (hne : v 1 i ≠ v 0 i)
    {W₀ W₁ W : ChartSet (n + 2) × (ChartSet n × ChartSet (n + 2))}
    (e₀ : W₀.2 = V) (e₁ : W₁.2 = V) (eW : W.2 = V)
    (hK₀ : (chartChain hn W₀.1).IsUniversalFor {stackFrame (v 0) hn})
    (hK₁ : (chartChain hn W₁.1).IsUniversalFor {stackFrame (v 1) hn})
    (hK : (chartChain hn W.1).IsUniversalFor {stackFrame (v 0) hn, stackFrame (v 1) hn})
    (h₀ : W₀ ≤ W) (h₁ : W₁ ≤ W) {l : (curlDiagram hn hn' d w).ring W} (hc : c ≠ 0)
    (hl : ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : (curlDiagram hn hn' d w).ring W →ₐ[ℂ] A) (t : A),
      IsStepCoord (v 1) (show (i : ℕ) < N by omega)
        ((chartChain hn W.1).map (φ.comp includeLeft).toRingHom) t →
          φ l = algebraMap ℂ A c * t ^ e) :
    (e ≤ 1 → ∀ y, ∃ p q, y - ((curlDiagram hn hn' d w).res h₁ q * l -
      (curlDiagram hn hn' d w).res h₀ p) ∈ curlIdeal hn hn' d w i W) ∧
    (1 ≤ e → ∀ p q, (curlDiagram hn hn' d w).res h₁ q * l -
        (curlDiagram hn hn' d w).res h₀ p ∈ curlIdeal hn hn' d w i W →
      p ∈ curlIdeal hn hn' d w i W₀ ∧ q ∈ curlIdeal hn hn' d w i W₁) := by
  obtain ⟨U₀, V₀⟩ := W₀
  obtain ⟨U₁, V₁⟩ := W₁
  obtain ⟨U, V'⟩ := W
  obtain rfl : V₀ = V := e₀
  obtain rfl : V₁ = V₀ := e₁
  obtain rfl : V' = V₁ := eW
  exact exists_lineDifferences hn i.is_le
    (isCapLineIdeal_curlIdeal hn hn' d w i U₀ _) (isCapLineIdeal_curlIdeal hn hn' d w i U₁ _)
    (isCapLineIdeal_curlIdeal hn hn' d w i U _)
    (((isUniversalFor_chartChain hn' _).1 _
      (Finset.mem_image_of_mem (wordFrame hn') hu)).map _)
    (hv 0) (hv 1) hne hK₀ hK₁ hK (g₀ := chartRes hn h₀.1) (g₁ := chartRes hn h₁.1)
    (map_chartRes hn h₀.1) (map_chartRes hn h₁.1) hc hl
    (res_curlDiagram_fst hn hn' d w h₀) (res_curlDiagram_fst hn hn' d w h₁)

/-- **Transitions `c t ^ e` with `e ≤ 1` make every section on both charts a difference.** -/
theorem surjective_pairDifference_curl {u : Fin n → Fin 2} (hu : u ∈ V.1.1)
    {v : Fin 2 → ℕ → Fin 2} (hv : ∀ c, IsPairInsertion (i : ℕ) (extendWord u) (v c))
    (hne : v 1 i ≠ v 0 i) (hfv : ∀ c, f c = fun k : Fin (n + 2) => v c k)
    (hS : S.HasTransition f V l) (hc : c ≠ 0)
    (hl : IsCurlPower hn hn' d w i V (v 1) f l c e) (he : e ≤ 1) :
    Function.Surjective (FinsetComplex.pairDifference ((twoSystem (X := chartDiagram hn d w)
      (Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)) f V).obj
        (S.restrictTo (curlIdeal hn hn' d w i)
          fun h => res_mem_curlIdeal hn hn' d w i h).toModule) 0 1) := by
  have hK := isUniversalFor_twoOpen hn (V.1, V.1) hfv
  have key := exists_curlDifferences hn hn' d w i hu hv hne (W₀ := twoOpen f V {0})
    (W₁ := twoOpen f V {1}) (W := twoOpen f V {0, 1}) rfl rfl rfl hK.1 hK.2.1 hK.2.2
    (le_twoOpen_left f V) (le_twoOpen_right f V) (l := l) (e := e) hc hl
  refine Subquotient.HasTransition.surjective_pairDifference (X := chartDiagram hn d w)
    (Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)) (S := S)
    (J := curlIdeal hn hn' d w i) (hJ := fun h => res_mem_curlIdeal hn hn' d w i h) (f := f)
    (V := V) (l := l) hS ?_ ?_
  · exact hasComponents_curlIdeal hn hn' d w i
  · exact key.1 he

/-- **Transitions `c t ^ e` with `e ≥ 1` make the difference of sections injective.** -/
theorem injective_pairDifference_curl {u : Fin n → Fin 2} (hu : u ∈ V.1.1)
    {v : Fin 2 → ℕ → Fin 2} (hv : ∀ c, IsPairInsertion (i : ℕ) (extendWord u) (v c))
    (hne : v 1 i ≠ v 0 i) (hfv : ∀ c, f c = fun k : Fin (n + 2) => v c k)
    (hS : S.HasTransition f V l) (hc : c ≠ 0)
    (hl : IsCurlPower hn hn' d w i V (v 1) f l c e) (he : 1 ≤ e) :
    Function.Injective (FinsetComplex.pairDifference ((twoSystem (X := chartDiagram hn d w)
      (Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)) f V).obj
        (S.restrictTo (curlIdeal hn hn' d w i)
          fun h => res_mem_curlIdeal hn hn' d w i h).toModule) 0 1) := by
  have hK := isUniversalFor_twoOpen hn (V.1, V.1) hfv
  have key := exists_curlDifferences hn hn' d w i hu hv hne (W₀ := twoOpen f V {0})
    (W₁ := twoOpen f V {1}) (W := twoOpen f V {0, 1}) rfl rfl rfl hK.1 hK.2.1 hK.2.2
    (le_twoOpen_left f V) (le_twoOpen_right f V) (l := l) (e := e) hc hl
  refine Subquotient.HasTransition.injective_pairDifference (X := chartDiagram hn d w)
    (Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)) (S := S)
    (J := curlIdeal hn hn' d w i) (hJ := fun h => res_mem_curlIdeal hn hn' d w i h) (f := f)
    (V := V) (l := l) hS ?_ ?_
  · exact hasComponents_curlIdeal hn hn' d w i
  · exact key.2 he

/-- On the two charts of any words over any open of the outer pairs the bundle changes by a
multiple of the power `e` of the coordinate of the second chart. -/
def HasCurlDegree (S : (curlDiagram hn hn' d w).Subquotient κ) (e : ℕ) : Prop :=
  ∀ (V : ChartSet n × ChartSet (n + 2)) (f : Fin 2 → Fin (n + 2) → Fin 2) (u : ℕ → Fin 2)
    (v : Fin 2 → ℕ → Fin 2), (∀ c, IsPairInsertion (i : ℕ) u (v c)) → v 1 i ≠ v 0 i →
    (∀ c, f c = fun k : Fin (n + 2) => v c k) →
      ∃ l c, S.HasTransition f V l ∧ c ≠ 0 ∧ IsCurlPower hn hn' d w i V (v 1) f l c e

/-- Degrees add. -/
theorem HasCurlDegree.tensor {μ : Type} [Fintype μ]
    {T : (curlDiagram hn hn' d w).Subquotient μ} {e' : ℕ}
    (hS : HasCurlDegree hn hn' d w i S e) (hT : HasCurlDegree hn hn' d w i T e') :
    HasCurlDegree hn hn' d w i (S.tensorSpan T) (e + e') := fun V f u v hv hne hfv => by
  obtain ⟨l, c, hl, hc, hl'⟩ := hS V f u v hv hne hfv
  obtain ⟨m, c', hm, hc', hm'⟩ := hT V f u v hv hne hfv
  exact ⟨l * m, c * c', hl.tensor hm, mul_ne_zero hc hc', hl'.mul hn hn' d w i hm'⟩

/-- **`E_i` of the middle chain has degree one.** -/
theorem hasCurlDegree_line :
    HasCurlDegree hn hn' d w i ((lineData hn d w i.castSucc).pullbackSpan (curlFst hn hn' d w)) 1 :=
  fun V f u v hv hne hfv => by
    obtain ⟨l, m, hl, -, hl', -⟩ := exists_curlTransitions hn hn' d w i (V := V) hv hne hfv
    exact ⟨l, 1, hl, one_ne_zero, hl'⟩

/-- **`E_{i+1}^∨` of the middle chain has degree one.** -/
theorem hasCurlDegree_dual :
    HasCurlDegree hn hn' d w i ((dualLineData hn d w i.succ).pullbackSpan (curlFst hn hn' d w)) 1 :=
  fun V f u v hv hne hfv => by
    obtain ⟨l, m, -, hm, -, hm'⟩ := exists_curlTransitions hn hn' d w i (V := V) hv hne hfv
    exact ⟨m, -1, hm, neg_ne_zero.2 one_ne_zero, hm'⟩

/-- **The bundle of the last chain has degree zero.** -/
theorem hasCurlDegree_last :
    HasCurlDegree hn hn' d w i (((lineData hn d w i.castSucc).pullbackSpan
      (GradedRingDiagram.Map.snd (chartDiagram hn d w) (chartDiagram hn d w))).pullbackSpan
        (curlPair₂ hn hn' d w)) 0 :=
  fun _ _ _ _ _ _ _ =>
    ⟨1, 1, hasTransition_curl_last hn hn' d w i, one_ne_zero, isCurlPower_one hn hn' d w i⟩

/-- **The unit has degree zero.** -/
theorem hasCurlDegree_unit :
    HasCurlDegree hn hn' d w i
      ((Subquotient.unit (crossingProduct hn d w)).pullbackSpan (curlPair₂ hn hn' d w)) 0 :=
  fun _ _ _ _ _ _ _ =>
    ⟨1, 1, hasTransition_pullback_unit _, one_ne_zero, isCurlPower_one hn hn' d w i⟩

/-- **The bundle of the twisted crossing has degree one.** -/
theorem hasCurlDegree_twistData :
    HasCurlDegree hn hn' d w i ((twistData hn d w i).pullbackSpan (curlPair₂ hn hn' d w)) 1 := by
  rw [← pullback_tensor, pullback_pullback (curlPair₂ hn hn' d w) (GradedRingDiagram.Map.fst _ _),
    Map.proj₂₃_comp_fst]
  exact (hasCurlDegree_dual hn hn' d w i).tensor hn hn' d w i (hasCurlDegree_last hn hn' d w i)

variable (hS : S.IsQuasicoherent) (hdeg : HasCurlDegree hn hn' d w i S e)

include hS hdeg

/-- **Of degree at most one**, a bundle on the composite has no cohomology along the lines in
positive degrees. -/
theorem isZero_homology_pushforwardSnd_curl_of_pos (he : e ≤ 1) {q : ℕ} (hq : 1 ≤ q) :
    IsZero ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
      ((derivedPushforwardSnd (chartDiagram hn d w)
          ((chartDiagram hn' d w).prod (chartDiagram hn d w))).obj
        ((DerivedCategory.singleFunctor _ 0).obj (S.restrictTo (curlIdeal hn hn' d w i)
          fun h => res_mem_curlIdeal hn hn' d w i h).toModule))) := by
  refine isZero_homology_pushforwardSnd_of_cech _ fun V => ?_
  obtain ⟨f, hf⟩ := exists_isBubbleWords (i : ℕ) (V.1, V.1)
  have hcov := isTwoCover_curlIdeal hn hn' d w i V hf
  obtain ⟨u, hu, v, hv, hfv⟩ := hf
  have hne : v 1 i ≠ v 0 i := by rw [(hv 0).2, (hv 1).2]; decide
  obtain ⟨l, c, hl, hc, hl'⟩ := hdeg V f (extendWord u) v (fun c => (hv c).1) hne hfv
  exact isZero_homology_cech_of_surjective (X := chartDiagram hn d w)
    (Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)) (J := curlIdeal hn hn' d w i)
    f V hcov (S.restrictTo (curlIdeal hn hn' d w i)
      fun h => res_mem_curlIdeal hn hn' d w i h).toModule
    (Subquotient.isCoherent_toModule (hS.restrictTo fun h => curlIdeal_le_span hn hn' d w i h))
    (fun U b hb x => Subquotient.smul_tot_restrictTo_eq_zero S
      (hasComponents_curlIdeal hn hn' d w i U) hb x)
    (surjective_pairDifference_curl hn hn' d w i hu (fun c => (hv c).1) hne hfv hl hc hl' he) hq

/-- **Of degree at least one**, a bundle on the composite has no cohomology along the lines in
degree zero. -/
theorem isZero_homology_pushforwardSnd_curl_zero (he : 1 ≤ e) :
    IsZero ((DerivedCategory.homologyFunctor _ 0).obj
      ((derivedPushforwardSnd (chartDiagram hn d w)
          ((chartDiagram hn' d w).prod (chartDiagram hn d w))).obj
        ((DerivedCategory.singleFunctor _ 0).obj (S.restrictTo (curlIdeal hn hn' d w i)
          fun h => res_mem_curlIdeal hn hn' d w i h).toModule))) := by
  refine isZero_homology_pushforwardSnd_of_cech (q := 0) _ fun V => ?_
  obtain ⟨f, hf⟩ := exists_isBubbleWords (i : ℕ) (V.1, V.1)
  have hcov := isTwoCover_curlIdeal hn hn' d w i V hf
  obtain ⟨u, hu, v, hv, hfv⟩ := hf
  have hne : v 1 i ≠ v 0 i := by rw [(hv 0).2, (hv 1).2]; decide
  obtain ⟨l, c, hl, hc, hl'⟩ := hdeg V f (extendWord u) v (fun c => (hv c).1) hne hfv
  exact isZero_homology_cech_zero_of_injective (X := chartDiagram hn d w)
    (Y := (chartDiagram hn' d w).prod (chartDiagram hn d w)) (J := curlIdeal hn hn' d w i)
    f V hcov (S.restrictTo (curlIdeal hn hn' d w i)
      fun h => res_mem_curlIdeal hn hn' d w i h).toModule
    (Subquotient.isCoherent_toModule (hS.restrictTo fun h => curlIdeal_le_span hn hn' d w i h))
    (fun U b hb x => Subquotient.smul_tot_restrictTo_eq_zero S
      (hasComponents_curlIdeal hn hn' d w i U) hb x)
    (injective_pairDifference_curl hn hn' d w i hu (fun c => (hv c).1) hne hfv hl hc hl' he)

end KernelCalculus.CautisKamnitzer

end
