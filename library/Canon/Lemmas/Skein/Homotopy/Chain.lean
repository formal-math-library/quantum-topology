/-
Homotopic core systems are related, given local constancy and density of knots.
-/
import Canon.Lemmas.Skein.Homotopy.LoopCurve
import Canon.Lemmas.Skein.Homotopy.CoreRelation
import Canon.Lemmas.Manifold.InteriorPush
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.CompactOpen

/-!
# From local constancy to homotopy invariance

The value of a framed link in an oriented three-manifold `M` under an unframed linear map on the
skein module at `A = -1` depends only on its core curves (`Skein.Homotopy.IsUnframed`).  This file
shows that it depends only on the free homotopy classes of the cores, from two properties of the
space `C(Circle, M)` of loops that are proved elsewhere and enter here as hypotheses:

* (`hA`, local constancy) every loop `γ` in the interior of `M` has a neighbourhood `N` such that
  replacing one curve of a core system by another one, both traced by loops in `N`, gives a
  related core system;
* (`hB`, density) every neighbourhood of a loop in the interior of `M` contains a loop that
  traces a knot missing finitely many given smooth closed curves.

The argument is a chain argument along a path of systems of loops: near each system of interior
loops all core systems are related, core systems are dense among the systems of interior
loops, and the unit interval is connected.  The argument works for every core relation
(`Skein.Homotopy.CoreRelation`).

## Main statements

* `Skein.Homotopy.rel_of_joinedIn`: a relation that is locally constant on a dense set `D` along
  a set `S` relates any two points of `D` that are joined by a path in `S`.
* `Skein.Homotopy.isCoreSystem_iff_forall_ne`: a core system is a system of pairwise disjoint
  knots.
* `Skein.Homotopy.CoreRelation.rel_of_joinedIn`: two core systems joined by a path of systems of
  interior loops are related.
* `Skein.Homotopy.CoreRelation.rel_of_forall_homotopic`: two core systems whose curves are freely
  homotopic, one by one, are related.
* `Skein.Homotopy.IsUnframed.eq_of_forall_homotopic`: two framed links whose core curves are freely
  homotopic, one by one, have the same value under an unframed linear map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

/-! ### Local constancy along a path -/

/-- **Local constancy along a path.**  Let `r` be a relation on a topological space that is
symmetric, and transitive through points of a set `D`.  Suppose that every point of a set `S`
has a neighbourhood in which all points of `D` are related to each other, and that `D` meets
every neighbourhood of every point of `S`.  Then two points of `D` that are joined by a path in
`S` are related. -/
theorem rel_of_joinedIn {X : Type*} [TopologicalSpace X] {D S : Set X} {r : X → X → Prop}
    (hsymm : ∀ d d', r d d' → r d' d)
    (htrans : ∀ d d' d'', d' ∈ D → r d d' → r d' d'' → r d d'')
    (hloc : ∀ x ∈ S, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧
      ∀ d ∈ D ∩ N, ∀ d' ∈ D ∩ N, r d d')
    (hdense : ∀ x ∈ S, ∀ N : Set X, IsOpen N → x ∈ N → (D ∩ N).Nonempty)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) (hxy : JoinedIn S x y) : r x y := by
  obtain ⟨γ, hγ⟩ := hxy
  -- `Q t d`: the point `d` of `D` lies in a neighbourhood of `γ t` on which `r` is constant
  let Q : unitInterval → X → Prop := fun t d =>
    d ∈ D ∧ ∃ N : Set X, IsOpen N ∧ γ t ∈ N ∧ d ∈ N ∧
      ∀ e ∈ D ∩ N, ∀ e' ∈ D ∩ N, r e e'
  have hQ2 : ∀ t d d', Q t d → Q t d' → r d d' := by
    rintro t d d' ⟨hd, N, hN, htN, hdN, hNr⟩ ⟨hd', N', hN', htN', hdN', hNr'⟩
    obtain ⟨e, he, heN⟩ := hdense (γ t) (hγ t) (N ∩ N') (hN.inter hN') ⟨htN, htN'⟩
    exact htrans d e d' he (hNr d ⟨hd, hdN⟩ e ⟨he, heN.1⟩)
      (hNr' e ⟨he, heN.2⟩ d' ⟨hd', hdN'⟩)
  have hQ3 : ∀ t, ∃ U : Set unitInterval, IsOpen U ∧ t ∈ U ∧
      ∀ t' ∈ U, ∀ d d', Q t d → Q t' d' → r d d' := by
    intro t
    obtain ⟨N, hN, htN, hNr⟩ := hloc (γ t) (hγ t)
    refine ⟨γ ⁻¹' N, hN.preimage γ.continuous, htN, fun t' ht' d d' hd hd' => ?_⟩
    obtain ⟨hd'D, N', hN', htN', hd'N', hNr'⟩ := hd'
    obtain ⟨e, he, heN⟩ := hdense (γ t') (hγ t') (N ∩ N') (hN.inter hN') ⟨ht', htN'⟩
    exact htrans d e d' he (hQ2 t d e hd ⟨he, N, hN, htN, heN.1, hNr⟩)
      (hNr' e ⟨he, heN.2⟩ d' ⟨hd'D, hd'N'⟩)
  have hQex : ∀ t, ∃ d, Q t d := by
    intro t
    obtain ⟨N, hN, htN, hNr⟩ := hloc (γ t) (hγ t)
    obtain ⟨e, he, heN⟩ := hdense (γ t) (hγ t) N hN htN
    exact ⟨e, he, N, hN, htN, heN, hNr⟩
  -- the times at which the local class is the class at time `0`
  let A : Set unitInterval := {t | ∀ d d', Q 0 d → Q t d' → r d d'}
  have hA0 : (0 : unitInterval) ∈ A := fun d d' hd hd' => hQ2 0 d d' hd hd'
  have hAopen : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨U, hU, htU, hUr⟩ := hQ3 t
    refine ⟨U, fun t' ht' d d' hd hd' => ?_, hU, htU⟩
    obtain ⟨e, he⟩ := hQex t
    exact htrans d e d' he.1 (ht d e hd he) (hUr t' ht' e d' he hd')
  have hAclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨U, hU, htU, hUr⟩ := hQ3 t
    refine ⟨U, fun t' ht' ht'A => ht fun d d' hd hd' => ?_, hU, htU⟩
    obtain ⟨e, he⟩ := hQex t'
    exact htrans d e d' he.1 (ht'A d e hd he) (hsymm _ _ (hUr t' ht' d' e hd' he))
  have hAuniv : A = Set.univ :=
    (isClopen_iff.mp ⟨hAclosed, hAopen⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, hA0⟩)
  have h1 : (1 : unitInterval) ∈ A := hAuniv ▸ Set.mem_univ _
  refine h1 x y ?_ ?_
  · obtain ⟨N, hN, htN, hNr⟩ := hloc (γ 0) (hγ 0)
    exact ⟨hx, N, hN, htN, by simpa using htN, hNr⟩
  · obtain ⟨N, hN, htN, hNr⟩ := hloc (γ 1) (hγ 1)
    exact ⟨hy, N, hN, htN, by simpa using htN, hNr⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Core systems as systems of disjoint knots -/

/-- A system of curves is a core system exactly when each of its curves is a knot, a core system
with one curve, and different curves of the system do not meet. -/
theorem isCoreSystem_iff_forall_ne {n : ℕ} {c : Fin n → ℝ → M} :
    IsCoreSystem I c ↔ (∀ i, IsCoreSystem I fun _ : Fin 1 => c i) ∧
      ∀ i j, i ≠ j → ∀ s s', c i s ≠ c j s' := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun i => ⟨fun _ => h1 i, fun _ => h2 i, fun _ => h3 i,
      fun _ _ s s' h => ⟨Subsingleton.elim _ _, (h4 i i s s' h).2⟩, fun _ => h5 i⟩,
      fun i j hij s s' h => hij (h4 i j s s' h).1⟩
  · rintro ⟨h, hne⟩
    refine ⟨fun i => (h i).1 0, fun i => (h i).2.1 0, fun i => (h i).2.2.1 0,
      fun i j s s' heq => ?_, fun i => (h i).2.2.2.2 0⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, ((h i).2.2.2.1 0 0 s s' heq).2⟩
    · exact absurd heq (hne i j hij s s')

/-- Two core systems with the same number of curves, no curve of the first meeting a curve of
the second, can be mixed: taking some curves from the second system and the others from the
first gives a core system. -/
theorem isCoreSystem_ite {n : ℕ} {c c' : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hc' : IsCoreSystem I c') (hne : ∀ i j s s', c i s ≠ c' j s') (T : Finset (Fin n)) :
    IsCoreSystem I fun i => if i ∈ T then c' i else c i := by
  rw [isCoreSystem_iff_forall_ne] at hc hc' ⊢
  refine ⟨fun i => ?_, fun i j hij s s' => ?_⟩
  · by_cases hi : i ∈ T
    · simpa only [if_pos hi] using hc'.1 i
    · simpa only [if_neg hi] using hc.1 i
  · by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp only [hi, hj, if_true, if_false]
    · exact hc'.2 i j hij s s'
    · exact (hne j i s' s).symm
    · exact hne i j s s'
    · exact hc.2 i j hij s s'

/-! ### Density of knots -/

/-- **Density of knots** among the loops of `M`: every neighbourhood of a loop in the interior
of `M` contains a loop that traces a knot and misses finitely many given smooth closed curves of
period one. -/
def KnotsDense (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Prop :=
  ∀ γ : C(Circle, M), (∀ z, I.IsInteriorPoint (γ z)) →
    ∀ N : Set C(Circle, M), IsOpen N → γ ∈ N →
      ∀ (m : ℕ) (f : Fin m → ℝ → M), (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) →
        (∀ j s, f j (s + 1) = f j s) →
        ∃ κ ∈ N, IsCoreSystem I (fun _ : Fin 1 => loopCurve κ) ∧ ∀ j s z, κ z ≠ f j s

/-- Density of knots, for curves to be missed that are indexed by any finite type. -/
theorem KnotsDense.exists_knot (hB : KnotsDense I M) {γ : C(Circle, M)}
    (hγ : ∀ z, I.IsInteriorPoint (γ z)) {N : Set C(Circle, M)} (hN : IsOpen N) (hγN : γ ∈ N)
    {ι : Type*} [Finite ι] (f : ι → ℝ → M)
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j))
    (hfp : ∀ j s, f j (s + 1) = f j s) :
    ∃ κ ∈ N, IsCoreSystem I (fun _ : Fin 1 => loopCurve κ) ∧
      ∀ j s s', loopCurve κ s ≠ f j s' := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨κ, hκN, hκ, hne⟩ := hB γ hγ N hN hγN m (fun j => f (e.symm j)) (fun j => hf _)
    (fun j s => hfp _ s)
  refine ⟨κ, hκN, hκ, fun j s s' => ?_⟩
  have h := hne (e j) s' (Circle.exp (2 * Real.pi * s))
  rwa [e.symm_apply_apply] at h

/-- **Generic systems.**  Given systems `x` of loops in the interior of `M`, neighbourhoods
`N i` of the loops `x i`, and finitely many smooth closed curves `f j`, there are loops
`a i ∈ N i` that trace a core system none of whose curves meets a curve `f j`. -/
theorem KnotsDense.exists_coreSystem (hB : KnotsDense I M) {n : ℕ} {x : Fin n → C(Circle, M)}
    (hx : ∀ i z, I.IsInteriorPoint (x i z)) {N : Fin n → Set C(Circle, M)}
    (hN : ∀ i, IsOpen (N i)) (hxN : ∀ i, x i ∈ N i) {ι : Type*} [Finite ι]
    (f : ι → ℝ → M)
    (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) (hfp : ∀ j s, f j (s + 1) = f j s) :
    ∃ a : Fin n → C(Circle, M), (∀ i, a i ∈ N i) ∧
      IsCoreSystem I (fun i => loopCurve (a i)) ∧
      ∀ i j s s', loopCurve (a i) s ≠ f j s' := by
  classical
  have key : ∀ T : Finset (Fin n), ∃ a : Fin n → C(Circle, M),
      (∀ i ∈ T, a i ∈ N i ∧ IsCoreSystem I (fun _ : Fin 1 => loopCurve (a i)) ∧
        ∀ j s s', loopCurve (a i) s ≠ f j s') ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ s s', loopCurve (a i) s ≠ loopCurve (a j) s' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨x, fun i hi => absurd hi (Finset.notMem_empty i),
        fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i₀ T hi₀ ih =>
      obtain ⟨a, ha, hne⟩ := ih
      obtain ⟨κ, hκN, hκ, hκne⟩ := hB.exists_knot (hx i₀) (hN i₀) (hxN i₀)
        (Sum.elim f fun j : {j // j ∈ T} => loopCurve (a j))
        (by
          rintro (j | j)
          · exact hf j
          · exact (ha j j.2).2.1.1 0)
        (by
          rintro (j | j) s
          · exact hfp j s
          · exact (ha j j.2).2.1.2.1 0 s)
      have hup : ∀ i, i ≠ i₀ → Function.update a i₀ κ i = a i := fun i hi =>
        Function.update_of_ne hi κ a
      have hT : ∀ i ∈ T, i ≠ i₀ := fun i hi h => hi₀ (h ▸ hi)
      refine ⟨Function.update a i₀ κ, fun i hi => ?_, fun i hi j hj hij s s' => ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · rw [Function.update_self]
          exact ⟨hκN, hκ, fun j s s' => hκne (Sum.inl j) s s'⟩
        · rw [hup i (hT i hi')]
          exact ha i hi'
      · rcases Finset.mem_insert.mp hi with rfl | hi' <;>
          rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hij
        · rw [Function.update_self, hup j (hT j hj')]
          exact hκne (Sum.inr ⟨j, hj'⟩) s s'
        · rw [Function.update_self, hup i (hT i hi')]
          exact (hκne (Sum.inr ⟨i, hi'⟩) s' s).symm
        · rw [hup i (hT i hi'), hup j (hT j hj')]
          exact hne i hi' j hj' hij s s'
  obtain ⟨a, ha, hne⟩ := key Finset.univ
  exact ⟨a, fun i => (ha i (Finset.mem_univ i)).1,
    isCoreSystem_iff_forall_ne.mpr ⟨fun i => (ha i (Finset.mem_univ i)).2.1,
      fun i j hij => hne i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩,
    fun i => (ha i (Finset.mem_univ i)).2.2⟩

/-! ### Local constancy -/

variable [IsManifold I ∞ M]

/-- **Local constancy** for a core relation: every loop `γ` in the interior of `M` has a
neighbourhood `N` in the space of loops such that two core systems that differ in one curve only,
traced in the one system by a loop `κ ∈ N` and in the other by a loop `κ' ∈ N`, are related. -/
def LoopsLocallyConstant {o : Manifold.Orientation I M} (r : CoreRelation o) : Prop :=
  ∀ γ : C(Circle, M), (∀ z, I.IsInteriorPoint (γ z)) →
    ∃ N : Set C(Circle, M), IsOpen N ∧ γ ∈ N ∧
      ∀ (n : ℕ) (c : Fin n → ℝ → M) (i : Fin n) (κ κ' : C(Circle, M)), κ ∈ N → κ' ∈ N →
        IsCoreSystem I (Function.update c i (loopCurve κ)) →
        IsCoreSystem I (Function.update c i (loopCurve κ')) →
        r.Rel (Function.update c i (loopCurve κ))
          (Function.update c i (loopCurve κ'))

/-- **One curve at a time.**  Let `N i` be sets of loops such that replacing one curve of a core
system by another one, both traced by loops in `N i`, gives a related core system.  Then two core
systems `d` and `a` traced by loops `d i`, `a i ∈ N i`, no curve of `d` meeting a curve of `a`,
are related: the curves of `d` are replaced by those of `a` one after the other. -/
theorem CoreRelation.rel_of_forall_mem {o : Manifold.Orientation I M} (r : CoreRelation o) {n : ℕ}
    {N : Fin n → Set C(Circle, M)}
    (hN : ∀ (i : Fin n) (m : ℕ) (c : Fin m → ℝ → M) (j : Fin m) (κ κ' : C(Circle, M)),
      κ ∈ N i → κ' ∈ N i → IsCoreSystem I (Function.update c j (loopCurve κ)) →
      IsCoreSystem I (Function.update c j (loopCurve κ')) →
      r.Rel (Function.update c j (loopCurve κ)) (Function.update c j (loopCurve κ')))
    {d a : Fin n → C(Circle, M)} (hd : IsCoreSystem I fun i => loopCurve (d i))
    (ha : IsCoreSystem I fun i => loopCurve (a i)) (hdN : ∀ i, d i ∈ N i)
    (haN : ∀ i, a i ∈ N i) (hne : ∀ i j s s', loopCurve (d i) s ≠ loopCurve (a j) s') :
    r.Rel (fun i => loopCurve (d i)) (fun i => loopCurve (a i)) := by
  classical
  have hmix : ∀ T : Finset (Fin n),
      IsCoreSystem I fun i => if i ∈ T then loopCurve (a i) else loopCurve (d i) :=
    isCoreSystem_ite hd ha hne
  have key : ∀ T : Finset (Fin n), r.Rel (fun i => loopCurve (d i))
      (fun i => if i ∈ T then loopCurve (a i) else loopCurve (d i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using r.refl fun i => loopCurve (d i)
    | insert i₀ T hi₀ ih =>
      refine r.trans (hmix T) ih ?_
      have h1 : (fun i => if i ∈ T then loopCurve (a i) else loopCurve (d i)) =
          Function.update (fun i => if i ∈ T then loopCurve (a i) else loopCurve (d i)) i₀
            (loopCurve (d i₀)) := by
        rw [Function.eq_update_iff]
        exact ⟨by simp [hi₀], fun _ _ => rfl⟩
      have h2 : (fun i => if i ∈ insert i₀ T then loopCurve (a i) else loopCurve (d i)) =
          Function.update (fun i => if i ∈ T then loopCurve (a i) else loopCurve (d i)) i₀
            (loopCurve (a i₀)) := by
        rw [Function.eq_update_iff]
        exact ⟨by simp, fun i hi => by simp [Finset.mem_insert, hi]⟩
      have h3 := hmix T
      have h4 := hmix (insert i₀ T)
      rw [h1] at h3
      rw [h2] at h4
      have h5 := hN i₀ n _ i₀ (d i₀) (a i₀) (hdN i₀) (haN i₀) h3 h4
      rw [← h1, ← h2] at h5
      exact h5
  simpa using key Finset.univ

/-- **Local constancy for systems of loops.**  Every system of loops in the interior of `M` has
a neighbourhood, in the space of systems of loops, in which all systems of loops that trace core
systems are related. -/
theorem LoopsLocallyConstant.exists_open {o : Manifold.Orientation I M} {r : CoreRelation o}
    (hA : LoopsLocallyConstant r) (hB : KnotsDense I M) {n : ℕ} {x : Fin n → C(Circle, M)}
    (hx : ∀ i z, I.IsInteriorPoint (x i z)) :
    ∃ N : Set (Fin n → C(Circle, M)), IsOpen N ∧ x ∈ N ∧ ∀ d ∈ N, ∀ d' ∈ N,
      IsCoreSystem I (fun i => loopCurve (d i)) → IsCoreSystem I (fun i => loopCurve (d' i)) →
      r.Rel (fun i => loopCurve (d i)) (fun i => loopCurve (d' i)) := by
  choose N hNo hxN hN using fun i => hA (x i) (hx i)
  refine ⟨Set.univ.pi N, isOpen_set_pi Set.finite_univ fun i _ => hNo i, fun i _ => hxN i,
    fun d hd d' hd' hdc hdc' => ?_⟩
  -- a core system in the same box that misses the curves of `d` and of `d'`
  obtain ⟨a, haN, ha, hane⟩ := hB.exists_coreSystem hx hNo hxN
    (Sum.elim (fun i => loopCurve (d i)) fun i => loopCurve (d' i))
    (by
      rintro (j | j)
      · exact hdc.1 j
      · exact hdc'.1 j)
    (by
      rintro (j | j) s
      · exact hdc.2.1 j s
      · exact hdc'.2.1 j s)
  have h1 := r.rel_of_forall_mem hN hdc ha (fun i => hd i (Set.mem_univ i)) haN
    fun i j s s' => (hane j (Sum.inl i) s' s).symm
  have h2 := r.rel_of_forall_mem hN hdc' ha (fun i => hd' i (Set.mem_univ i)) haN
    fun i j s s' => (hane j (Sum.inr i) s' s).symm
  exact r.trans ha h1 (r.symm h2)

omit [IsManifold I ∞ M] in
/-- Density of core systems: every neighbourhood of a system of loops in the interior of `M`
contains a system of loops that traces a core system. -/
theorem KnotsDense.exists_coreSystem_mem (hB : KnotsDense I M) {n : ℕ}
    {x : Fin n → C(Circle, M)} (hx : ∀ i z, I.IsInteriorPoint (x i z))
    {N : Set (Fin n → C(Circle, M))} (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ d ∈ N, IsCoreSystem I fun i => loopCurve (d i) := by
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.mp hN x hxN
  obtain ⟨a, haN, ha, -⟩ := hB.exists_coreSystem hx (fun i => (hu i).1) (fun i => (hu i).2)
    (fun j : Fin 0 => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
  exact ⟨a, hsub fun i _ => haN i, ha⟩

/-! ### Homotopy invariance -/

/-- **Core systems joined through interior loops are related.**  Assume local constancy and
density of knots.  If two systems of loops that trace core systems are joined by a path of
systems of loops in the interior of `M`, then the two core systems are related. -/
theorem CoreRelation.rel_of_joinedIn {o : Manifold.Orientation I M} (r : CoreRelation o)
    (hA : LoopsLocallyConstant r) (hB : KnotsDense I M) {n : ℕ} {c c' : Fin n → C(Circle, M)}
    (hc : IsCoreSystem I fun i => loopCurve (c i))
    (hc' : IsCoreSystem I fun i => loopCurve (c' i))
    (h : JoinedIn {x : Fin n → C(Circle, M) | ∀ i z, I.IsInteriorPoint (x i z)} c c') :
    r.Rel (fun i => loopCurve (c i)) (fun i => loopCurve (c' i)) :=
  Skein.Homotopy.rel_of_joinedIn (D := {d : Fin n → C(Circle, M) | IsCoreSystem I fun i => loopCurve (d i)})
    (r := fun d d' => r.Rel (fun i => loopCurve (d i)) (fun i => loopCurve (d' i)))
    (fun _ _ h => r.symm h) (fun _ _ _ hd' h h' => r.trans hd' h h')
    (fun x hx => by
      obtain ⟨N, hN, hxN, hr⟩ := hA.exists_open hB hx
      exact ⟨N, hN, hxN, fun d hd d' hd' => hr d hd.2 d' hd'.2 hd.1 hd'.1⟩)
    (fun x hx N hN hxN => by
      obtain ⟨d, hdN, hd⟩ := hB.exists_coreSystem_mem hx hN hxN
      exact ⟨d, hd, hdN⟩)
    hc hc' h

omit [IsManifold I ∞ M] in
/-- A homotopy of loops through interior points joins its two ends in the space of loops in the
interior of `M`. -/
theorem joinedIn_curry (Φ : C(unitInterval × Circle, M)) (hΦ : ∀ p, I.IsInteriorPoint (Φ p)) :
    JoinedIn {κ : C(Circle, M) | ∀ z, I.IsInteriorPoint (κ z)} (Φ.curry 0) (Φ.curry 1) :=
  ⟨⟨Φ.curry, rfl, rfl⟩, fun t z => hΦ (t, z)⟩

/-- Two loops in the interior of `M` that are homotopic in `M` are joined by a path of loops in
the interior of `M`: the homotopy is pushed into the interior. -/
theorem joinedIn_of_homotopic [T2Space M] [FiniteDimensional ℝ E] {γ γ' : C(Circle, M)}
    (hγ : ∀ z, I.IsInteriorPoint (γ z)) (hγ' : ∀ z, I.IsInteriorPoint (γ' z))
    (h : γ.Homotopic γ') :
    JoinedIn {κ : C(Circle, M) | ∀ z, I.IsInteriorPoint (κ z)} γ γ' := by
  obtain ⟨G⟩ := h
  obtain ⟨p, hp, hp0, -, hpint, hpK⟩ :=
    Manifold.exists_interiorPush (I := I) (hγ 1) (isCompact_range G.continuous)
  let Φa : C(unitInterval × Circle, M) :=
    ⟨fun q => p (q.1, γ q.2),
      hp.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
  let Φb : C(unitInterval × Circle, M) :=
    ⟨fun q => p (1, G q), hp.comp (continuous_const.prodMk G.continuous)⟩
  let Φc : C(unitInterval × Circle, M) :=
    ⟨fun q => p (q.1, γ' q.2),
      hp.comp (continuous_fst.prodMk (γ'.continuous.comp continuous_snd))⟩
  have ha := joinedIn_curry Φa fun q => hpint q.1 _ (hγ q.2)
  have hb := joinedIn_curry Φb fun q => hpK _ (Set.mem_range_self q)
  have hc := joinedIn_curry Φc fun q => hpint q.1 _ (hγ' q.2)
  have e1 : Φa.curry 0 = γ := by
    ext z
    exact hp0 (γ z)
  have e2 : Φa.curry 1 = Φb.curry 0 := by
    ext z
    show p (1, γ z) = p (1, G (0, z))
    rw [G.apply_zero]
  have e3 : Φb.curry 1 = Φc.curry 1 := by
    ext z
    show p (1, G (1, z)) = p (1, γ' z)
    rw [G.apply_one]
  have e4 : Φc.curry 0 = γ' := by
    ext z
    exact hp0 (γ' z)
  rw [e1, e2] at ha
  rw [e3] at hb
  rw [e4] at hc
  exact ha.trans (hb.trans hc.symm)

/-- **Homotopy invariance for a core relation.**  Assume local constancy and density of knots.
Then two core systems whose curves are freely homotopic, one by one, are related. -/
theorem CoreRelation.rel_of_forall_homotopic [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} (r : CoreRelation o) (hA : LoopsLocallyConstant r)
    (hB : KnotsDense I M) {n : ℕ} {c c' : Fin n → C(Circle, M)}
    (hc : IsCoreSystem I fun i => loopCurve (c i))
    (hc' : IsCoreSystem I fun i => loopCurve (c' i)) (h : ∀ i, (c i).Homotopic (c' i)) :
    r.Rel (fun i => loopCurve (c i)) (fun i => loopCurve (c' i)) := by
  have hint : ∀ {d : Fin n → C(Circle, M)}, IsCoreSystem I (fun i => loopCurve (d i)) →
      ∀ i z, I.IsInteriorPoint (d i z) := by
    intro d hd i z
    obtain ⟨s, hs⟩ : d i z ∈ Set.range (loopCurve (d i)) := by
      rw [range_loopCurve]
      exact Set.mem_range_self z
    exact hs ▸ hd.2.2.2.2 i s
  have hj : ∀ i, JoinedIn {κ : C(Circle, M) | ∀ z, I.IsInteriorPoint (κ z)} (c i) (c' i) :=
    fun i => joinedIn_of_homotopic (hint hc i) (hint hc' i) (h i)
  exact r.rel_of_joinedIn hA hB hc hc'
    ⟨Path.pi fun i => (hj i).somePath, fun t i z => (hj i).somePath_mem t z⟩

/-- **Homotopy invariance for an unframed linear map** on the skein module at `A = -1`.  Assume
local constancy and density of knots.  Then two framed links in an oriented three-manifold whose
core curves are freely homotopic, one by one, have the same value. -/
theorem IsUnframed.eq_of_forall_homotopic [T2Space M] {o : Manifold.Orientation I M} {R N : Type*}
    [CommRing R] [AddCommGroup N] [Module R N] {T : SkeinModule o R (-1) →ₗ[R] N}
    (hT : IsUnframed T) (hE : Module.finrank ℝ E = 3)
    (hA : LoopsLocallyConstant (CoreRelation.skein hE hT)) (hB : KnotsDense I M) {k : ℕ}
    {L L' : FramedLink I M} {c c' : Fin k → C(Circle, M)} (hL : L.HasCores c)
    (hL' : L'.HasCores c') (h : ∀ i, (c i).Homotopic (c' i)) :
    T (.mk o R (-1) L) = T (.mk o R (-1) L') := by
  have hf := isFraming_of_hasCores hL
  have hf' := isFraming_of_hasCores hL'
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  exact (CoreRelation.skein hE hT).rel_of_forall_homotopic hA hB hf.isCoreSystem hf'.isCoreSystem h
    L L' hf hf'

end Skein.Homotopy
