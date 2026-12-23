/-
Knot invariants whose graded components are Vassiliev invariants with the identity symbols.
-/
import Canon.ChordDiagram.WeightFunctional
import Canon.ChordDiagram.DiagramClass
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.Knot.HomCountLimit

/-!
# Universal invariants

Let `J` be a function of knots in `ℝ³` with values in the completed space of unframed chord
diagrams on a circle, such that for every `n` its term of degree `n` is a Vassiliev invariant of
order at most `n` whose symbol sends every chord diagram with `n` chords to its own class. The
final Kontsevich integral is such a function. This file derives, from these two properties alone
and the theory of the symbol (`Canon.Lemmas.Vassiliev.Fundamental.Assembly`), that `J` is a
universal Vassiliev invariant:

* `Vassiliev.isSymbol_weightFunctional`, `Vassiliev.not_isVassilievOfOrderLE_of_isSymbol`: an
  unframed weight system `w` of order `n`, applied to the term of degree `n`, gives an invariant
  of order at most `n` with the symbol `w`, of order exactly `n` if `w` is not zero;
* `Vassiliev.mem_span_weightFunctional`: every Vassiliev invariant is a linear combination of
  these invariants;
* `Vassiliev.eq_of_forall_isVassilievOfOrderLE`, `Vassiliev.eq_of_apply_eq`: over a field, two
  knots have the same value of `J` exactly when all Vassiliev invariants agree on them.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot ChordDiagram

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {d : ℕ}

/-! ### Symbols and additive maps -/

/-- An additive map applied to a Vassiliev invariant of order at most `d` gives one. -/
theorem isVassilievOfOrderLE_map
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) (φ : A →+ B) :
    Link.IsVassilievOfOrderLE d fun K => φ (v K) := by
  refine ⟨fun L L' h => congrArg φ (hv.1 L L' h), fun k K T hk hT => ?_⟩
  have h := congrArg φ (hv.2 k K T hk hT)
  rw [map_sum, map_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun ε _ => (map_zsmul φ _ _).symm

/-- An additive map applied to an invariant and to its symbol gives an invariant and its
symbol. -/
theorem isSymbol_map
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {f : {D : OnCircles 1 // D.order = d} → A} (h : IsSymbol d v f) (φ : A →+ B) :
    IsSymbol d (fun K => φ (v K)) fun D => φ (f D) := by
  intro D
  refine ⟨isVassilievOfOrderLE_map (h D).1 φ, fun k K T hD hT => ?_⟩
  show _ = φ (f D)
  rw [← (h D).2 k K T hD hT, map_sum]
  exact Finset.sum_congr rfl fun ε _ => (map_zsmul φ _ _).symm

/-- The difference of two invariants has the difference of their symbols as its symbol. -/
theorem isSymbol_sub
    {v v' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {f f' : {D : OnCircles 1 // D.order = d} → A} (h : IsSymbol d v f) (h' : IsSymbol d v' f') :
    IsSymbol d (v - v') (f - f') := by
  intro D
  refine ⟨⟨fun L L' hL => ?_, fun k K T hk hT => ?_⟩, fun k K T hD hT => ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, (h D).1.1 L L' hL, (h' D).1.1 L L' hL]
  · simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, (h D).1.2 k K T hk hT,
      (h' D).1.2 k K T hk hT, sub_zero]
  rw [Pi.sub_apply, ← (h D).2 k K T hD hT, ← (h' D).2 k K T hD hT, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ε _ => by rw [Pi.sub_apply, smul_sub]

/-- An invariant of knots has at most one symbol in each order. -/
theorem isSymbol_unique
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {f f' : {D : OnCircles 1 // D.order = d} → A} (h : IsSymbol d v f) (h' : IsSymbol d v f') :
    f = f' :=
  funext fun D => isSymbolAt_unique (h D) (h' D)

/-- An invariant of knots whose symbol in order `d` does not vanish is not zero and is not a
Vassiliev invariant of order less than `d`. -/
theorem not_isVassilievOfOrderLE_of_isSymbol
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {f : {D : OnCircles 1 // D.order = d} → A} (h : IsSymbol d v f) (hf : f ≠ 0) :
    v ≠ 0 ∧ ∀ m, m < d → ¬ Link.IsVassilievOfOrderLE m v := by
  obtain ⟨D, hD⟩ := Function.ne_iff.1 hf
  obtain ⟨k, K, hK⟩ := exists_chordDiagram_eq D.1
  have hk : k = d := by rw [← D.2, ← hK, MarkedSingularLink.order_chordDiagram]
  subst hk
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  have hsum := (h D).2 k K T hK hT
  refine ⟨fun h0 => hD ?_, fun m hm hv => hD ?_⟩
  · rw [← hsum, h0]
    simp
  · obtain ⟨F, hF, -, hc⟩ := hT
    rw [← hsum]
    exact hv.2 k K T hm ⟨F, hF, hc⟩

/-! ### Weight systems applied to an invariant with the identity symbol -/

section Weight

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The functional of an unframed weight system takes at the class of a chord diagram the value
of the weight system at the diagram. -/
theorem weightFunctional_apply_unframedClass (w : unframedWeightSystem R n)
    (D : {D : OnCircles 1 // D.order = n}) :
    weightFunctional R n w (unframedClass R n D) = w.1 D := by
  change Finsupp.linearCombination R (extendByZero R n w.1) (Finsupp.single D.1 1) = _
  rw [Finsupp.linearCombination_single, one_smul, extendByZero, dif_pos D.2]

/-- If the symbol of an invariant with values in the space of unframed chord diagrams of order
`n` sends every chord diagram to its class, then an unframed weight system `w` of order `n`
applied to the invariant gives an invariant with the symbol `w`. -/
theorem isSymbol_weightFunctional
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
      ReducedSpace.degree R 1 n}
    (hs : IsSymbol n v (unframedClass R n)) (w : unframedWeightSystem R n) :
    IsSymbol n (fun K => weightFunctional R n w (v K)) w.1 := by
  have h := isSymbol_map hs (weightFunctional R n w).toAddMonoidHom
  have e : (fun D => (weightFunctional R n w).toAddMonoidHom (unframedClass R n D)) = w.1 :=
    funext fun D => weightFunctional_apply_unframedClass w D
  rw [e] at h
  exact h

end Weight

/-! ### Universality -/

section Universal

variable {R : Type*} [CommRing R]
  {J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed R 1}

/-- Let the term of degree `n` of `J` be, for every `n`, a Vassiliev invariant of order at most
`n` whose symbol sends every chord diagram to its class. Then every Vassiliev invariant of knots
is a linear combination of the invariants `K ↦ w (J K)`, for unframed weight systems `w` of all
orders: subtracting the invariant of the symbol lowers the order. -/
theorem mem_span_weightFunctional
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => J K n)
    (hS : ∀ n, IsSymbol n (fun K => J K n) (unframedClass R n)) {d : ℕ}
    {u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hu : Link.IsVassilievOfOrderLE d u) :
    u ∈ Submodule.span R {v | ∃ (n : ℕ) (w : unframedWeightSystem R n),
      v = fun K => weightFunctional R n w (J K n)} := by
  induction d generalizing u with
  | zero =>
    set W : unframedWeightSystem R 0 :=
      ⟨braidSymbol 0 (braidVal u), braidSymbol_mem_unframedWeightSystem hu⟩ with hW
    set u' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R :=
      fun K => weightFunctional R 0 W (J K 0) with hu'
    have h1 : Link.IsVassilievOfOrderLE 0 u' :=
      isVassilievOfOrderLE_map (hV 0) (weightFunctional R 0 W).toAddMonoidHom
    have h2 : Link.IsVassilievOfOrderLE 0 (u - u') :=
      (invariantsOfOrderLE R 1 0).sub_mem hu h1
    have h3 : IsSymbol 0 (u - u') 0 := by
      have h := isSymbol_sub (isSymbol_braidSymbol hu) (isSymbol_weightFunctional (hS 0) W)
      rwa [sub_self] at h
    have h4 : u - u' = 0 :=
      eq_zero_of_braidSymbol_eq_zero h2 (isSymbol_unique (isSymbol_braidSymbol h2) h3)
    rw [sub_eq_zero.1 h4]
    exact Submodule.subset_span ⟨0, W, rfl⟩
  | succ d ih =>
    set W : unframedWeightSystem R (d + 1) :=
      ⟨braidSymbol (d + 1) (braidVal u), braidSymbol_mem_unframedWeightSystem hu⟩ with hW
    set u' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R :=
      fun K => weightFunctional R (d + 1) W (J K (d + 1)) with hu'
    have h1 : Link.IsVassilievOfOrderLE (d + 1) u' :=
      isVassilievOfOrderLE_map (hV (d + 1)) (weightFunctional R (d + 1) W).toAddMonoidHom
    have h2 : Link.IsVassilievOfOrderLE (d + 1) (u - u') :=
      (invariantsOfOrderLE R 1 (d + 1)).sub_mem hu h1
    have h3 : IsSymbol (d + 1) (u - u') 0 := by
      have h := isSymbol_sub (isSymbol_braidSymbol hu)
        (isSymbol_weightFunctional (hS (d + 1)) W)
      rwa [sub_self] at h
    have h4 : Link.IsVassilievOfOrderLE d (u - u') :=
      isVassilievOfOrderLE_of_braidSymbol_eq_zero h2
        (isSymbol_unique (isSymbol_braidSymbol h2) h3)
    have h5 : u = (u - u') + u' := (sub_add_cancel u u').symm
    rw [h5]
    exact Submodule.add_mem _ (ih h4) (Submodule.subset_span ⟨d + 1, W, rfl⟩)

/-- A linear combination of the invariants `K ↦ w (J K)`, for unframed weight systems `w`, is a
Vassiliev invariant, if the terms of `J` are. -/
theorem exists_isVassilievOfOrderLE_of_mem_span
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => J K n)
    {u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hu : u ∈ Submodule.span R {v | ∃ (n : ℕ) (w : unframedWeightSystem R n),
      v = fun K => weightFunctional R n w (J K n)}) :
    ∃ d, Link.IsVassilievOfOrderLE d u := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, w, rfl⟩ := hv
    exact ⟨n, isVassilievOfOrderLE_map (hV n) (weightFunctional R n w).toAddMonoidHom⟩
  | zero => exact ⟨0, (invariantsOfOrderLE R 1 0).zero_mem⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨d, hd⟩ := hv
    obtain ⟨d', hd'⟩ := hv'
    exact ⟨max d d', (invariantsOfOrderLE R 1 (max d d')).add_mem
      (hd.mono (le_max_left _ _)) (hd'.mono (le_max_right _ _))⟩
  | smul c v _ hv =>
    obtain ⟨d, hd⟩ := hv
    exact ⟨d, (invariantsOfOrderLE R 1 d).smul_mem c hd⟩

/-- If all Vassiliev invariants agree on two knots, then so do the invariants `K ↦ w (J K)`;
conversely, under the hypotheses of `Vassiliev.mem_span_weightFunctional`, knots with the same
value of `J` are not separated by any Vassiliev invariant. -/
theorem apply_eq_of_apply_eq
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => J K n)
    (hS : ∀ n, IsSymbol n (fun K => J K n) (unframedClass R n))
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (h : J K = J K')
    {d : ℕ} {u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hu : Link.IsVassilievOfOrderLE d u) : u K = u K' := by
  have key : ∀ v ∈ Submodule.span R {v | ∃ (n : ℕ) (w : unframedWeightSystem R n),
      v = fun K => weightFunctional R n w (J K n)}, v K = v K' := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, w, rfl⟩ := hv
      show weightFunctional R n w (J K n) = weightFunctional R n w (J K' n)
      rw [h]
    | zero => rfl
    | add v v' _ _ hv hv' => rw [Pi.add_apply, Pi.add_apply, hv, hv']
    | smul c v _ hv => rw [Pi.smul_apply, Pi.smul_apply, hv]
  exact key u (mem_span_weightFunctional hV hS hu)

end Universal

section Field

variable {F : Type*} [Field F]
  {J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed F 1}

/-- Over a field, two knots on which all Vassiliev invariants agree have the same value of
every function `J` whose terms are Vassiliev invariants: the linear functionals on the space of
unframed chord diagrams of order `n` are the unframed weight systems, and they separate its
points. -/
theorem eq_of_forall_isVassilievOfOrderLE
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => J K n)
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ∀ (d : ℕ) (u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F),
      Link.IsVassilievOfOrderLE d u → u K = u K') : J K = J K' := by
  funext n
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro φ
  have h1 := h n (fun K => weightFunctional F n ((weightFunctional F n).symm φ) (J K n))
    (isVassilievOfOrderLE_map (hV n)
      (weightFunctional F n ((weightFunctional F n).symm φ)).toAddMonoidHom)
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [map_sub, h1, sub_self]

end Field

end Vassiliev

end
