/-
The span of three handles is invariant under the stabiliser and commutative.
-/
import Canon.Lemmas.StableMappingClass.Kernel.WindowShear
import Canon.Lemmas.StableMappingClass.Torelli.NeighbourGeneration
import Canon.Lemmas.StableMappingClass.Torelli.NormalGeneration
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.StableMappingClass.Torelli.Lantern

/-!
# Invariance of the span of three handles

Conjugation by an element of two neighbouring handles keeps the classes of three handles in their
span, and fixes them if it is in the Torelli group: when the handles are four it is enough to look
at commutators with shears of the two untouched handles, which commute with it.  So the span is
the image of the Torelli group, and that image is commutative.

## Main results

* `StableMappingClass.Kernel.WindowData.windowSpan_eq_range`
* `StableMappingClass.Kernel.WindowData.commute_windowSpan`
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson (wordTorelli tau homAction)
open StableMappingClass.Handles (IsNeighbours stabExt)

noncomputable section

namespace StableMappingClass.Kernel

variable {g : ℕ} {K : Subgroup (wordStabilizer g)} [K.Normal]

/-- The classes that conjugation by `β` on `U` keeps in the span, fixing them if `β` is in the
Torelli group. -/
def keptBy (K : Subgroup (wordStabilizer g)) [K.Normal] (U : Fin 2 ↪o Fin g)
    (β : wordStabilizer 2) : Subgroup (wordStabilizer g ⧸ K) where
  carrier := {x | MulAut.conj (stabExt U β : wordStabilizer g ⧸ K) x ∈ windowSpan K ∧
    ((β : MulAut (FreeGroup (Fin 2 ⊕ Fin 2))) ∈ wordTorelli 2 →
      MulAut.conj (stabExt U β : wordStabilizer g ⧸ K) x = x)}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, fun _ => map_one _⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1,
    fun h => by rw [map_mul, ha.2 h, hb.2 h]⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv]; exact inv_mem ha.1,
    fun h => by rw [map_inv, ha.2 h]⟩

namespace WindowData

variable (D : WindowData K)
include D

/-- Conjugation by two of the handles of a window. -/
theorem mem_keptBy_of_subset {U : Fin 2 ↪o Fin g} {T : Fin 3 ↪o Fin g}
    (hU : ∀ i, U i ∈ Set.range T) (β : wordStabilizer 2) (y : wordTorelli 3) :
    windowHom K T y ∈ keptBy K U β := by
  obtain ⟨W, rfl⟩ := exists_trans_eq T U hU
  refine ⟨?_, fun hβ => ?_⟩ <;> rw [MulAut.conj_apply, conj_windowHom]
  · exact windowHom_mem_windowSpan T _
  · refine D.windowHom_congr T (Multiplicative.toAdd.injective ?_)
    have h : homAction 3 (Handles.ext W β) = 1 :=
      (Handles.ext_mem_wordTorelli W hβ).2
    rw [tau_conj_stabExt, h, show (1 : Homology 3 ≃ₗ[ℤ] Homology 3).toLinearMap = LinearMap.id
      from rfl, exteriorPower.map_id, LinearMap.id_apply]

/-- A conjugate of a wedge element by two handles stays in the span if together there are at most
three handles. -/
theorem conj_mem_windowSpan_of_window {V : Fin 2 ↪o Fin g} {T T' : Fin 3 ↪o Fin g}
    {p : Fin 3 → Fin 3 ⊕ Fin 3} (hV : ∀ i, V i ∈ Set.range T')
    (hp : ∀ j, T (Sum.elim id id (p j)) ∈ Set.range T') {y : wordTorelli 3}
    (hy : (tau 3 y).toAdd = wedgeBasis p) (γ : wordStabilizer 2) :
    MulAut.conj (stabExt V γ : wordStabilizer g ⧸ K) (windowHom K T y) ∈ windowSpan K := by
  obtain ⟨p', hp'⟩ := exists_sumMap_eq T' (Sum.map T T ∘ p) fun j => by
    convert hp j using 1
    rw [Function.comp_apply]
    rcases p j with i | i <;> rfl
  obtain ⟨y', hy'⟩ := Johnson.tau_surjective (g := 3) (Multiplicative.ofAdd (wedgeBasis p'))
  rw [D.windowHom_eq_of_wedge hp'.symm hy (y' := y') (by rw [hy', toAdd_ofAdd])]
  exact (D.mem_keptBy_of_subset hV γ y').1

/-- The wedge of a class with the two classes of a handle, conjugated by another pair. -/
theorem conj_mem_windowSpan_of_value {V : Fin 2 ↪o Fin g} {T : Fin 3 ↪o Fin g} {i : Fin 3}
    (hi : T i ∈ Set.range V) (γ : wordStabilizer 2) {y : wordTorelli 3} {u : Homology 3}
    (hy : (tau 3 y).toAdd =
      wedge u (Finsupp.single (.inl i) 1) (Finsupp.single (.inr i) 1)) :
    MulAut.conj (stabExt V γ : wordStabilizer g ⧸ K) (windowHom K T y) ∈ windowSpan K := by
  classical
  set P : Set (Fin 3 → Fin 3 ⊕ Fin 3) := Set.range fun c => ![c, .inl i, .inr i]
  have hspan : (tau 3 y).toAdd ∈ Submodule.span ℤ (wedgeBasis '' P) := by
    let L : Homology 3 →ₗ[ℤ] ⋀[ℤ]^3 (Homology 3) :=
      (exteriorPower.ιMulti ℤ 3).toMultilinearMap.toLinearMap
        ![0, Finsupp.single (Sum.inl i) 1, Finsupp.single (Sum.inr i) 1] 0
    have hL : ∀ v, L v = wedge v (Finsupp.single (.inl i) 1) (Finsupp.single (.inr i) 1) :=
      fun v => congrArg (exteriorPower.ιMulti ℤ 3) (funext fun j => by fin_cases j <;> rfl)
    rw [hy, ← hL]
    clear hy
    induction u using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single c n =>
      rw [← Finsupp.smul_single_one, map_smul, hL]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, rfl⟩, ?_⟩)
      rw [wedgeBasis_eq_wedge]
      rfl
  suffices h : windowHom K T y ∈
      (windowSpan K).comap (MulAut.conj (stabExt V γ : wordStabilizer g ⧸ K)).toMonoidHom from h
  refine (Subgroup.closure_le _).2 ?_ (D.mem_closure_of_tau_mem_span T hspan)
  rintro _ ⟨_, ⟨c, rfl⟩, z, hz, rfl⟩
  obtain ⟨T', hT'⟩ := exists_window D.three_le {T (Sum.elim id id c), V 0, V 1}
    Finset.card_le_three
  obtain ⟨k, hk⟩ := hi
  have hV : ∀ j, V j ∈ Set.range T' := fun j => hT' _ (by fin_cases j <;> simp)
  refine D.conj_mem_windowSpan_of_window hV (fun j => ?_) hz γ
  fin_cases j
  exacts [hT' _ (by simp), hk ▸ hV k, hk ▸ hV k]

/-- **Four handles.** Conjugation by neighbouring handles of elements of three. -/
theorem mem_keptBy {U : Fin 2 ↪o Fin g} (hU : IsNeighbours U) (T : Fin 3 ↪o Fin g)
    (β : wordStabilizer 2) (y : wordTorelli 3) : windowHom K T y ∈ keptBy K U β := by
  classical
  -- classes of chosen handles disjoint from `U` are fixed
  have hfix : ∀ {k : ℕ} (V : Fin k ↪o Fin g) (σ : wordStabilizer k), (∀ j, U j ∉ Set.range V) →
      MulAut.conj (stabExt U β : wordStabilizer g ⧸ K) (stabExt V σ : wordStabilizer g ⧸ K) =
        stabExt V σ := fun V σ h => by
    rw [MulAut.conj_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg _ (Subtype.ext (Handles.conj_ext_of_disjoint hU h β.2 σ.1))
  by_cases hfree : ∀ j, U j ∉ Set.range T
  · have e := hfix T (torelliIncl 3 y) hfree
    refine ⟨?_, fun _ => e⟩
    exact (congrArg (· ∈ windowSpan K) e).mpr (windowHom_mem_windowSpan T y)
  push Not at hfree
  obtain ⟨a, i₀, hi₀⟩ := hfree
  refine (Subgroup.closure_le _).2 ?_ (D.mem_closure_of_tau_mem_span T (P := Set.univ) (y := y)
    (by rw [Set.image_univ, span_wedgeBasis]; exact Submodule.mem_top))
  rintro _ ⟨p, -, z, hz, rfl⟩
  by_cases hp : Function.Injective (Sum.elim id id ∘ p)
  · set W := Fin.succAboveOrderEmb i₀
    by_cases hall : ∀ j, U j ∈ Set.range T
    · exact D.mem_keptBy_of_subset hall β z
    push Not at hall
    obtain ⟨b, hb⟩ := hall
    have hab : a ≠ b := fun h => hb (h ▸ ⟨i₀, hi₀⟩)
    have hd : ∀ j, U j ∉ Set.range (W.trans T) := by
      rintro j ⟨m, hm⟩
      rcases eq_or_ne j a with rfl | hj
      · exact Fin.succAbove_ne i₀ m (T.injective (hm.trans hi₀.symm))
      · exact hb ⟨W m, (show b = j by omega) ▸ hm⟩
    refine (Subgroup.closure_le _).2 ?_ (D.mem_closure_shear T i₀ hp hz)
    rintro _ ⟨γ, x, z', hx, hz', rfl⟩
    -- the inner element in the window of `U` and the handle of the shear
    obtain ⟨T', hT'⟩ := exists_window D.three_le {U 0, U 1, T (W 0)} Finset.card_le_three
    have hU' : ∀ j, U j ∈ Set.range T' := fun j => hT' _ (by fin_cases j <;> simp)
    obtain ⟨U', hUT⟩ := exists_trans_eq T' U hU'
    obtain ⟨i, hi⟩ := hT' (T (W 0)) (by simp)
    obtain ⟨x', hx'⟩ := exists_sumMap_eq T' (fun _ : Unit => Sum.map T T x) fun _ => by
      rcases x with m | m <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hx <;> subst hx <;>
        simpa [hi₀] using hU' a
    obtain ⟨y', hy'⟩ := Johnson.tau_surjective (g := 3)
      (Multiplicative.ofAdd (wedgeBasis ![x' (), .inl i, .inr i]))
    have e : windowHom K T z' = windowHom K T' y' := D.windowHom_eq_of_wedge
      (p := ![x, .inl (W 0), .inr (W 0)]) (p' := ![x' (), .inl i, .inr i])
      (funext fun j => by
        fin_cases j
        exacts [(congrFun hx' ()).symm, congrArg Sum.inl hi.symm, congrArg Sum.inr hi.symm])
      hz' (by rw [hy', toAdd_ofAdd])
    have hX := D.mem_keptBy_of_subset hU' β y'
    refine ⟨?_, fun h => by rw [map_commutatorElement, hfix _ γ hd, e, hX.2 h]⟩
    rw [map_commutatorElement, hfix _ γ hd, commutatorElement_def, e]
    set X := MulAut.conj (stabExt U β : wordStabilizer g ⧸ K) (windowHom K T' y') with hXdef
    refine mul_mem ?_ (inv_mem hX.1)
    rw [hXdef, ← hUT, MulAut.conj_apply, conj_windowHom]
    refine D.conj_mem_windowSpan_of_value (i := i) ⟨0, hi.symm⟩ γ
      (u := homAction 3 (Handles.ext U' β) (Finsupp.single (x' ()) 1)) ?_
    have hfixed : ∀ c : Fin 3 ⊕ Fin 3, Sum.elim id id c = i →
        homAction 3 (Handles.ext U' β) (Finsupp.single c 1) = Finsupp.single c 1 :=
      fun c hc => Unimodular.homAction_ext_single U' _ (by
        rintro ⟨j, hj⟩
        refine hd j ⟨0, ?_⟩
        rw [← hUT]
        exact hi.symm.trans (congrArg T' (hj.trans hc)).symm) 1
    rw [tau_conj_stabExt, hy', toAdd_ofAdd, wedgeBasis_eq_wedge, wedge,
      exteriorPower.map_apply_ιMulti]
    refine congrArg (exteriorPower.ιMulti ℤ 3) (funext fun j => ?_)
    fin_cases j
    exacts [rfl, hfixed _ rfl, hfixed _ rfl]
  -- a handle is missing: two handles
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, Sum.elim id id (p j) ≠ m := by
    simpa [Function.Surjective] using fun h => hp (Finite.injective_iff_surjective.2 h)
  set W := Fin.succAboveOrderEmb m
  by_cases hd : ∀ j, U j ∉ Set.range (W.trans T)
  · obtain ⟨r, hr⟩ := exists_sumMap_eq W p fun j => Fin.exists_succAbove_eq (hm j)
    obtain ⟨v, hv⟩ := Johnson.tau_surjective (g := 2) (Multiplicative.ofAdd (wedgeBasis r))
    rw [D.windowHom_eq_of_subwindow T W (z := v) (by rw [hz, hr]) (by rw [hv, toAdd_ofAdd])]
    have e := hfix (W.trans T) (torelliIncl 2 v) hd
    refine ⟨(congrArg (· ∈ windowSpan K) e).mpr ?_, fun _ => e⟩
    change windowHom K (W.trans T) v ∈ windowSpan K
    rw [windowHom_trans]
    exact windowHom_mem_windowSpan T _
  · push Not at hd
    obtain ⟨c, n, hn⟩ := hd
    obtain ⟨T', hT'⟩ := exists_window D.three_le {U 0, U 1, T (W (1 - n))} Finset.card_le_three
    have hU' : ∀ j, U j ∈ Set.range T' := fun j => hT' _ (by fin_cases j <;> simp)
    have hW : ∀ k, T (W k) ∈ Set.range T' := fun k => by
      rcases eq_or_ne k n with rfl | h
      · exact (show T (W k) = U c from hn) ▸ hU' c
      · rw [show k = 1 - n by omega]
        exact hT' _ (by simp)
    obtain ⟨p', hp'⟩ := exists_sumMap_eq T' (Sum.map T T ∘ p) fun j => by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (hm j)
      convert hW k using 1
      rw [Fin.succAboveOrderEmb_apply, hk, Function.comp_apply]
      rcases p j with i | i <;> rfl
    obtain ⟨y', hy'⟩ := Johnson.tau_surjective (g := 3) (Multiplicative.ofAdd (wedgeBasis p'))
    rw [D.windowHom_eq_of_wedge hp'.symm hz (y' := y') (by rw [hy', toAdd_ofAdd])]
    exact D.mem_keptBy_of_subset hU' β y'

/-- The span of three handles is normal. -/
theorem normal_windowSpan : (windowSpan K).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
  rintro x -
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  have key : ∀ (U : Fin 2 ↪o Fin g), IsNeighbours U → ∀ β : wordStabilizer 2,
      windowSpan K ≤ (windowSpan K).comap
        (MulAut.conj (stabExt U β : wordStabilizer g ⧸ K)).toMonoidHom := fun U hU β =>
    (Subgroup.closure_le _).2 fun _ ⟨T, z, e⟩ => e ▸ (D.mem_keptBy hU T β z).1
  have hle : wordStabilizer g ≤ (Subgroup.comap (QuotientGroup.mk' K)
      (Subgroup.normalizer (windowSpan K : Set (wordStabilizer g ⧸ K)))).map
        (wordStabilizer g).subtype := by
    refine (Torelli.wordStabilizer_le_closure_neighbourExtensions (by
      have := D.three_le; omega)).trans ((Subgroup.closure_le _).2 ?_)
    rintro _ hx
    obtain ⟨U, hU, β, hβ, rfl⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hβ
    refine ⟨stabExt U ⟨P.aut, WordTable.twistPairs_mem hP⟩, ?_, rfl⟩
    refine Subgroup.mem_comap.2 (Subgroup.mem_normalizer_iff.2 fun h => ⟨key U hU _ (x := h), ?_⟩)
    intro hh
    have h' := key U hU (⟨P.aut, WordTable.twistPairs_mem hP⟩ : wordStabilizer 2)⁻¹ hh
    simpa [map_inv, mul_assoc] using h'
  obtain ⟨s, hs, e⟩ := hle σ.2
  obtain rfl := Subtype.ext e
  exact hs

/-- A normal subgroup with the first map holds the image of the Torelli group. -/
theorem range_le_of_normal {N : Subgroup (wordStabilizer g ⧸ K)} (hN : N.Normal)
    (hB : ((Torelli.bpMap 0 1 (lt_of_lt_of_le (by omega) D.three_le) : wordStabilizer g) :
      wordStabilizer g ⧸ K) ∈ N) :
    ((QuotientGroup.mk' K).comp (torelliIncl g)).range ≤ N := by
  rintro _ ⟨α, rfl⟩
  refine Torelli.ker_wordAction_le (hN.comap (QuotientGroup.mk' K)) ?_
    (show torelliIncl g α ∈ (Torelli.wordAction g).ker from α.2.2)
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · have := hN.comap (QuotientGroup.mk' K)
    exact Torelli.bpMap_mem_normal _ hB hi
  · rw [SetLike.mem_coe, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).2 (D.seps _ _ _)]
    exact one_mem _

/-- The first map is fixed among the classes of three handles. -/
theorem bpMap_mem_centralizer :
    ((Torelli.bpMap 0 1 (lt_of_lt_of_le (by omega) D.three_le) : wordStabilizer g) :
      wordStabilizer g ⧸ K) ∈ Subgroup.centralizer (windowSpan K : Set (wordStabilizer g ⧸ K)) ⊓
        windowSpan K := by
  have h2 : 2 ≤ g := le_trans (by omega) D.three_le
  set β := Torelli.bpMap 0 1 one_lt_two
  have e : (Torelli.bpMap 0 1 (lt_of_lt_of_le (by omega) D.three_le) : wordStabilizer g) =
      stabExt (Handles.firstHandles h2) β :=
    Subtype.ext (Torelli.ext_firstHandles_bpMap h2 one_lt_two).symm
  have hβ := Johnson.bpMap_mem_wordTorelli 0 1 (one_lt_two (α := ℕ))
  have hU : IsNeighbours (Handles.firstHandles h2) := rfl
  refine ⟨?_, ?_⟩
  · rw [e]
    refine Subgroup.mem_centralizer_iff.2 ?_
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨T, z, rfl⟩ := hx
      exact (mul_inv_eq_iff_eq_mul.1 ((D.mem_keptBy hU T β z).2 hβ)).symm
    | one => simp
    | mul a b _ _ ha hb => exact Commute.mul_left ha hb
    | inv a _ ha => exact Commute.inv_left ha
  · obtain ⟨T, hT⟩ := exists_window D.three_le {Handles.firstHandles h2 0,
      Handles.firstHandles h2 1} (Finset.card_le_two.trans (by omega))
    obtain ⟨W, hW⟩ := exists_trans_eq T (Handles.firstHandles h2)
      fun j => hT _ (by fin_cases j <;> simp)
    rw [e, ← hW, show (stabExt (W.trans T) β : wordStabilizer g ⧸ K) =
      windowHom K (W.trans T) ⟨β, hβ⟩ from rfl, windowHom_trans]
    exact windowHom_mem_windowSpan T _

/-- **The span of three handles is the image of the Torelli group.** -/
theorem windowSpan_eq_range :
    windowSpan K = ((QuotientGroup.mk' K).comp (torelliIncl g)).range :=
  le_antisymm ((Subgroup.closure_le _).2 fun _ ⟨T, z, e⟩ => ⟨torelliExt T z, e⟩)
    (D.range_le_of_normal D.normal_windowSpan D.bpMap_mem_centralizer.2)

/-- **The span of three handles is commutative.** -/
theorem commute_windowSpan {x y : wordStabilizer g ⧸ K} (hx : x ∈ windowSpan K)
    (hy : y ∈ windowSpan K) : Commute x y := by
  have := D.normal_windowSpan
  rw [D.windowSpan_eq_range] at hy
  exact Subgroup.mem_centralizer_iff.1
    (D.range_le_of_normal inferInstance D.bpMap_mem_centralizer.1 hy) x hx

end WindowData

end StableMappingClass.Kernel
