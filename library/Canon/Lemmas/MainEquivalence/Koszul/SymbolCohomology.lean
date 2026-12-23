import Canon.Lemmas.MainEquivalence.Frame.FilteredLength
import Canon.Lemmas.MainEquivalence.Koszul.SymbolCochains

/-!
# The cohomology of filtered operators

The Koszul cohomology of commuting filtered operators is at most as long as that of their symbols.
In a degree below one without cohomology, the difference is bounded by the cohomology of the symbols
one degree below.

## Main results

* `Koszul.HasSymbols.length_cohomology_le`
* `Koszul.HasSymbols.length_cohomology_symbols_le`
* `Koszul.HasSymbols.finite_cohomology`
-/

noncomputable section

open Function

namespace Module

variable {k H H' : Type*} [Ring k] [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']

/-- A sum of finitely many submodules is at most as long as they are together. -/
theorem length_iSup_le {ι : Type*} [Fintype ι] (V : ι → Submodule k H) :
    length k ↥(⨆ i, V i) ≤ ∑ i, length k (V i) := by
  classical
  rw [← length_pi_of_fintype, Submodule.iSup_eq_range_dfinsupp_lsum]
  refine (length_le_of_surjective _ (LinearMap.surjective_rangeRestrict _)).trans ?_
  exact (DFinsupp.linearEquivFunOnFintype (R := k) (M := fun i => V i)).length_eq.le

/-- A quotient is noetherian if a noetherian module determines its elements. -/
theorem isNoetherian_of_ker_le [IsNoetherian k H'] {X : Type*} [AddCommGroup X] [Module k X]
    (f : X →ₗ[k] H) (hf : Surjective f) (g : X →ₗ[k] H')
    (h : LinearMap.ker g ≤ LinearMap.ker f) : IsNoetherian k H := by
  have : IsNoetherian k (X ⧸ LinearMap.ker g) :=
    isNoetherian_of_linearEquiv g.quotKerEquivRange.symm
  refine isNoetherian_of_surjective ((LinearMap.ker g).liftQ f h)
    (LinearMap.range_eq_top.2 fun y => ?_)
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Submodule.mkQ _ x, rfl⟩

/-- **Filtered modules are noetherian** if the graded modules are. -/
theorem isNoetherian_of_filtration [IsNoetherian k H'] {Z : Type*} [AddCommGroup Z] [Module k Z]
    (π : Z →ₗ[k] H) (hπ : Surjective π) {W : ℤ → Submodule k Z} (hW : Monotone W)
    (h : ∀ x, ∃ m, x ∈ W m) {q : ℤ} (hq : W q ≤ LinearMap.ker π) {V : ℤ → Submodule k H'}
    (hV : iSupIndep V) (φ : ∀ m, W m →ₗ[k] V m)
    (hφ : ∀ m x, φ m x = 0 → π x ∈ (W (m - 1)).map π) : IsNoetherian k H := by
  have h1 (m : ℤ) (hm : q ≤ m) : IsNoetherian k ((W m).map π) := by
    induction m, hm using Int.leInduction with
    | base =>
      rw [LinearMap.le_ker_iff_map.1 hq]
      infer_instance
    | succ m hm ih =>
      refine (isNoetherian_iff_submodule_quotient
        (((W m).map π).submoduleOf ((W (m + 1)).map π))).2
        ⟨isNoetherian_of_linearEquiv
          (Submodule.submoduleOfEquivOfLe (Submodule.map_mono (hW (by omega)))).symm, ?_⟩
      refine isNoetherian_of_ker_le (Submodule.mkQ _ ∘ₗ π.submoduleMap (W (m + 1)))
        ((Submodule.mkQ_surjective _).comp (LinearMap.submoduleMap_surjective π _)) (φ (m + 1))
        fun x hx => (Submodule.Quotient.mk_eq_zero _).2 ?_
      have h2 := hφ (m + 1) x hx
      rwa [add_sub_cancel_right] at h2
  obtain ⟨N, hN⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep hV).bddAbove
  have h2 (m : ℤ) (hm : max q N ≤ m) : (W m).map π ≤ (W (max q N)).map π := by
    induction m, hm using Int.leInduction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine le_trans ?_ ih
      rintro _ ⟨x, hx, rfl⟩
      have h3 : V (m + 1) = ⊥ := by
        by_contra h3
        have := hN h3
        omega
      have h4 := hφ (m + 1) ⟨x, hx⟩ (Subtype.ext ((Submodule.mem_bot k).1 (h3.le (φ _ _).2)))
      rwa [add_sub_cancel_right] at h4
  have h5 : (W (max q N)).map π = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨x, rfl⟩ := hπ y
    obtain ⟨m, hm⟩ := h x
    exact h2 (max (max q N) m) (le_max_left _ _) ⟨x, hW (le_max_right _ _) hm, rfl⟩
  exact isNoetherian_top_iff.1 (h5 ▸ h1 _ (le_max_left _ _))

/-- The ranges of orthogonal projections are independent. -/
theorem iSupIndep_range {ι : Type*} [DecidableEq ι] {P : ι → Module.End k H}
    (hP : ∀ i j x, P i (P j x) = if i = j then P j x else 0) :
    iSupIndep fun i => LinearMap.range (P i) := by
  refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨y, rfl⟩ := hx
  have h1 : (⨆ j, ⨆ _ : j ≠ i, LinearMap.range (P j)) ≤ LinearMap.ker (P i) := by
    refine iSup₂_le fun j hj => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, hP, if_neg hj.symm]
  have h2 := h1 hx'
  rwa [LinearMap.mem_ker, hP, if_pos rfl] at h2

end Module

namespace Koszul

variable {n : ℕ} {A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup G]
  [Module A G] {F : ℤ → Submodule A M} {e : Fin n → ℤ} {f : Fin n → Module.End A M}

theorem component_component (l : ℤ) (a : Finset (Fin n) → M) :
    component (R := A) l (component (R := A) l a) = component (R := A) l a :=
  component_eq_self.2 fun t ht => (component_apply l a t).trans (if_neg ht)

variable (F e f) in
/-- The cochains of one degree and level whose differential has a lower level. -/
def almostCocycles (l m : ℤ) : Submodule A (Finset (Fin n) → M) :=
  level F e m ⊓ (level F e (m - 1)).comap (deriv f) ⊓ LinearMap.eqLocus (component l) .id

theorem mem_almostCocycles {l m : ℤ} {a : Finset (Fin n) → M} (ha : a ∈ level F e m)
    (ha' : a ∈ cocycles f l) : a ∈ almostCocycles F e f l m :=
  ⟨⟨ha, (congrArg (· ∈ level F e (m - 1)) ha'.1).mpr (zero_mem _)⟩, ha'.2⟩

namespace HasSymbols

variable {p : ℤ → Module.End A G} {φ : Fin n → Module.End A G} {σ : ∀ m, F m →ₗ[A] G}
  (h : HasSymbols F e f p φ σ)

include h in
theorem gradedPart_mem_cocycles {l : ℤ} (m : ℤ) {b : Finset (Fin n) → G} (hb : b ∈ cocycles φ l) :
    gradedPart p e m b ∈ cocycles φ l :=
  ⟨(h.deriv_gradedPart m b).trans ((congrArg _ hb.1).trans (map_zero _)),
    (gradedPart_component p e m l b).symm.trans (congrArg _ hb.2)⟩

/-- The projection of the cohomology of the symbols to one level. -/
def cohomologyPart (l m : ℤ) : Module.End A (Cohomology φ l) :=
  Submodule.mapQ _ _ ((gradedPart p e m).restrict fun _ => h.gradedPart_mem_cocycles m) (by
    rintro a ⟨c, hc⟩
    exact ⟨gradedPart p e m c, (h.deriv_gradedPart m c).trans (congrArg _ hc)⟩)

theorem cohomologyPart_cohomologyPart {l : ℤ} (i j : ℤ) (x : Cohomology φ l) :
    h.cohomologyPart l i (h.cohomologyPart l j x) =
      if i = j then h.cohomologyPart l j x else 0 := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  split_ifs with hij
  · exact congrArg (Submodule.mkQ _) (Subtype.ext
      ((h.gradedPart_gradedPart i j b.1).trans (if_pos hij)))
  · exact (congrArg (Submodule.mkQ _) (Subtype.ext
      ((h.gradedPart_gradedPart i j b.1).trans (if_neg hij)))).trans (map_zero _)

include h in
theorem cochainSymbol_mem_cocycles {l m : ℤ} (a : almostCocycles F e f l m) :
    cochainSymbol σ e m ⟨a, a.2.1.1⟩ ∈ cocycles φ l := by
  refine ⟨(h.cochainSymbol_deriv _).symm.trans ((h.cochainSymbol_eq_zero_iff _).2 a.2.1.2), ?_⟩
  exact (cochainSymbol_component σ _ l).symm.trans (congrArg _ (Subtype.ext a.2.2))

/-- The class of the symbol of a cochain. -/
def symbolClass (l m : ℤ) :
    almostCocycles F e f l m →ₗ[A] LinearMap.range (h.cohomologyPart l m) :=
  LinearMap.codRestrict _ (Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (cocycles φ l)
    (cochainSymbol σ e m ∘ₗ Submodule.inclusion fun _ ha => ha.1.1)
      h.cochainSymbol_mem_cocycles) fun a =>
    ⟨Submodule.mkQ _ ⟨_, h.cochainSymbol_mem_cocycles a⟩, congrArg (Submodule.mkQ _)
      (Subtype.ext (h.gradedPart_cochainSymbol _))⟩

theorem symbolClass_eq_zero_iff {l m : ℤ} (a : almostCocycles F e f l m) :
    h.symbolClass l m a = 0 ↔
      ∃ c ∈ level F e m, component (R := A) (l - 1) c = c ∧
        a.1 - deriv f c ∈ level F e (m - 1) := by
  have h1 (c : level F e m) : a.1 - deriv f c ∈ level F e (m - 1) ↔
      cochainSymbol σ e m ⟨a, a.2.1.1⟩ = deriv φ (cochainSymbol σ e m c) := by
    rw [← h.cochainSymbol_deriv, ← sub_eq_zero, ← map_sub, h.cochainSymbol_eq_zero_iff]
    rfl
  refine Subtype.ext_iff.trans ((Submodule.Quotient.mk_eq_zero _).trans ⟨?_, ?_⟩)
  · rintro ⟨b, hb⟩
    have hb' : deriv φ b = cochainSymbol σ e m ⟨a, a.2.1.1⟩ := hb
    obtain ⟨c, hc⟩ := h.exists_cochainSymbol_eq (m := m)
      (b := gradedPart p e m (component (R := A) (l - 1) b)) (by
        rw [h.gradedPart_gradedPart, if_pos rfl])
    refine ⟨_, component_mem_level c.2 (l - 1), component_component _ _,
      (h1 ⟨_, component_mem_level c.2 (l - 1)⟩).2 ?_⟩
    rw [cochainSymbol_component, hc, ← gradedPart_component, component_component,
      h.deriv_gradedPart, deriv_component, sub_add_cancel, hb', (h.cochainSymbol_mem_cocycles a).2]
    exact (h.gradedPart_cochainSymbol _).symm
  · rintro ⟨c, hc, -, hac⟩
    exact ⟨_, ((h1 ⟨c, hc⟩).1 hac).symm⟩

theorem exists_sum_cohomologyPart {l : ℤ} (x : Cohomology φ l) :
    ∃ s : Finset ℤ, ∑ m ∈ s, h.cohomologyPart l m x = x := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨s, hs⟩ := h.exists_sum_gradedPart b.1
  refine ⟨s, ?_⟩
  have h1 : b = ∑ m ∈ s, ⟨_, h.gradedPart_mem_cocycles m b.2⟩ := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hs.symm)
  exact ((congrArg (Submodule.mkQ _) h1).trans (map_sum _ _ _)).symm

theorem iSupIndep_cohomologyPart (l : ℤ) :
    iSupIndep fun m => LinearMap.range (h.cohomologyPart l m) :=
  Module.iSupIndep_range h.cohomologyPart_cohomologyPart

/-- The class of the symbol of a cocycle. -/
def cocycleClass (l m : ℤ) :
    (level F e m).submoduleOf (cocycles f l) →ₗ[A] LinearMap.range (h.cohomologyPart l m) :=
  h.symbolClass l m ∘ₗ LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ Submodule.subtype _)
    fun x => mem_almostCocycles x.2 x.1.2

include h in
theorem exists_mem_level (a : Finset (Fin n) → M) : ∃ m, a ∈ level F e m := by
  choose m hm using fun t => h.exists_mem (a t)
  obtain ⟨N, hN⟩ := Finite.exists_le fun t => m t - ∑ i ∈ tᶜ, e i
  exact ⟨N, mem_level.2 fun t => h.monotone (sub_le_iff_le_add.1 (hN t)) (hm t)⟩

include h in
theorem level_mono : Monotone (level F e) := fun _ _ hm _ ha =>
  mem_level.2 fun t => h.monotone (by omega) (mem_level.1 ha t)

variable (hf : ∀ i j, Commute (f i) (f j)) (hF : IsLowAcyclic F e f)

include hf in
theorem mkQ_mem_map_of_cocycleClass_eq_zero {l m : ℤ}
    (x : (level F e m).submoduleOf (cocycles f l)) (hx : h.cocycleClass l m x = 0) :
    Submodule.mkQ ((LinearMap.range (deriv f)).submoduleOf (cocycles f l)) x ∈
      ((level F e (m - 1)).submoduleOf (cocycles f l)).map (Submodule.mkQ _) := by
  obtain ⟨c, -, hc, hxc⟩ := (h.symbolClass_eq_zero_iff _).1 hx
  refine ⟨⟨x.1.1 - deriv f c, sub_mem x.1.2 ⟨deriv_deriv hf c, ?_⟩⟩, hxc,
    (Submodule.Quotient.eq _).2 ⟨-c, ?_⟩⟩
  · exact (sub_add_cancel l 1 ▸ (deriv_component f (l - 1) c).symm).trans (congrArg _ hc)
  · rw [map_neg]
    exact (sub_sub_cancel_left x.1.1 _).symm

include hF in
theorem exists_submoduleOf_le_ker (l : ℤ) : ∃ q, (level F e q).submoduleOf (cocycles f l) ≤
    LinearMap.ker (Submodule.mkQ ((LinearMap.range (deriv f)).submoduleOf (cocycles f l))) := by
  obtain ⟨q, hq⟩ := hF
  refine ⟨q, fun x hx => ?_⟩
  obtain ⟨c, -, hc⟩ := hq q le_rfl x.1 hx x.2.1
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, hc⟩

include h hf hF

/-- **The cohomology of filtered operators** is at most as long as that of the symbols. -/
theorem length_cohomology_le (l : ℤ) :
    Module.length A (Cohomology f l) ≤ Module.length A (Cohomology φ l) := by
  obtain ⟨q, hq⟩ := exists_submoduleOf_le_ker hF l
  exact Module.length_le_of_filtration (W := fun m => (level F e m).submoduleOf (cocycles f l))
    (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    (fun _ _ hm => Submodule.comap_mono (h.level_mono hm)) (fun x => h.exists_mem_level x.1) hq
    (h.iSupIndep_cohomologyPart l) (h.cocycleClass l)
    fun _ => h.mkQ_mem_map_of_cocycleClass_eq_zero hf

/-- The cohomology is finitely generated if that of the symbols is. -/
theorem finite_cohomology [IsNoetherianRing A] (l : ℤ) [Module.Finite A (Cohomology φ l)] :
    Module.Finite A (Cohomology f l) := by
  obtain ⟨q, hq⟩ := exists_submoduleOf_le_ker hF l
  have : IsNoetherian A (Cohomology f l) := Module.isNoetherian_of_filtration
    (W := fun m => (level F e m).submoduleOf (cocycles f l)) (Submodule.mkQ _)
    (Submodule.mkQ_surjective _) (fun _ _ hm => Submodule.comap_mono (h.level_mono hm))
    (fun x => h.exists_mem_level x.1) hq (h.iSupIndep_cohomologyPart l) (h.cocycleClass l)
    fun _ => h.mkQ_mem_map_of_cocycleClass_eq_zero hf
  infer_instance

/-- In a degree without cohomology of the symbols, cocycles are coboundaries of cochains of the same
level. -/
theorem exists_deriv_eq (l : ℤ) [Subsingleton (Cohomology φ (l + 1))] {m : ℤ}
    {a : Finset (Fin n) → M} (ha : a ∈ level F e m) (ha' : a ∈ cocycles f (l + 1)) :
    ∃ c ∈ level F e m, component (R := A) l c = c ∧ deriv f c = a := by
  obtain ⟨q, hq⟩ := hF
  have h1 (m : ℤ) (hm : m ≤ q) (a : Finset (Fin n) → M) (ha : a ∈ level F e m)
      (ha' : a ∈ cocycles f (l + 1)) :
      ∃ c ∈ level F e m, component (R := A) l c = c ∧ deriv f c = a := by
    obtain ⟨c, hc, rfl⟩ := hq m hm a ha ha'.1
    exact ⟨_, component_mem_level hc l, component_component l c,
      (deriv_component f l c).trans ha'.2⟩
  rcases le_total m q with hm | hm
  · exact h1 m hm a ha ha'
  induction m, hm using Int.leInduction generalizing a with
  | base => exact h1 q le_rfl a ha ha'
  | succ m hm ih =>
    obtain ⟨c, hc, hc', hac⟩ := (h.symbolClass_eq_zero_iff
      ⟨a, mem_almostCocycles ha ha'⟩).1 (Subsingleton.elim _ _)
    rw [add_sub_cancel_right] at hc' hac
    obtain ⟨b, hb, hb', hab⟩ := ih hac (sub_mem ha' ⟨deriv_deriv hf c,
      (deriv_component f l c).symm.trans (congrArg _ hc')⟩)
    refine ⟨b + c, add_mem (h.level_mono (by omega) hb) hc, ?_, ?_⟩
    · rw [map_add, hb', hc']
    · rw [map_add, hab, sub_add_cancel]

theorem cocycleClass_surjective (l m : ℤ) [Subsingleton (Cohomology φ (l + 1))] :
    Surjective (h.cocycleClass l m) := by
  rintro ⟨_, x, rfl⟩
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨a, ha⟩ := h.exists_cochainSymbol_eq (m := m) (b := gradedPart p e m b) (by
    rw [h.gradedPart_gradedPart, if_pos rfl])
  have ha' : cochainSymbol σ e m ⟨_, component_mem_level a.2 l⟩ = gradedPart p e m b := by
    rw [cochainSymbol_component, ha]
    exact (h.gradedPart_mem_cocycles m b.2).2
  have h1 : deriv f (component (R := A) l a.1) ∈ level F e (m - 1) :=
    (h.cochainSymbol_eq_zero_iff ⟨_, deriv_mem_level h.apply_mem (component_mem_level a.2 l)⟩).1
      ((h.cochainSymbol_deriv _).trans ((congrArg _ ha').trans (h.gradedPart_mem_cocycles m b.2).1))
  obtain ⟨c, hc, hc', hac⟩ := h.exists_deriv_eq hf hF l h1
    ⟨deriv_deriv hf _, (deriv_component f l _).symm.trans (congrArg _ (component_component l _))⟩
  refine ⟨⟨⟨component (R := A) l a.1 - c, ?_, ?_⟩,
    sub_mem (component_mem_level a.2 l) (h.level_mono (by omega) hc)⟩, Subtype.ext
      (congrArg (Submodule.mkQ _) (Subtype.ext ?_))⟩
  · exact (map_sub _ _ _).trans (sub_eq_zero.2 hac.symm)
  · exact (map_sub _ _ _).trans (congrArg₂ _ (component_component l _) hc')
  · have h2 := (h.cochainSymbol_eq_zero_iff ⟨c, h.level_mono (by omega) hc⟩).2 hc
    exact (map_sub (cochainSymbol σ e m) ⟨_, component_mem_level a.2 l⟩ _).trans
      ((congrArg₂ _ ha' h2).trans (sub_zero _))

/-- In a degree below one without cohomology, the cohomology of the symbols is at most as long as
that of the operators together with that of the symbols one degree below. -/
theorem length_cohomology_symbols_le (l : ℤ) [Subsingleton (Cohomology φ (l + 1))] :
    Module.length A (Cohomology φ l) ≤
      Module.length A (Cohomology f l) + Module.length A (Cohomology φ (l - 1)) := by
  let C : Submodule A (Finset (Fin n) → M) := LinearMap.eqLocus (component (l - 1)) .id
  have h0 (c : Finset (Fin n) → M) :
      deriv f (component (R := A) (l - 1) c) = component (R := A) l (deriv f c) := by
    rw [deriv_component, sub_add_cancel]
  let d : C →ₗ[A] cocycles f l := (deriv f).restrict fun c hc =>
    ⟨deriv_deriv hf c, (h0 c).symm.trans (congrArg _ hc)⟩
  have h1 : LinearMap.range d = (LinearMap.range (deriv f)).submoduleOf (cocycles f l) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, hc⟩
      exact ⟨⟨_, component_component (l - 1) c⟩, Subtype.ext
        ((h0 c).trans ((congrArg _ hc).trans x.2.2))⟩
  have h2 := Module.sum_length_le_of_filtration (k := A) (A := C) (B := cocycles f l) d
    (F := fun m => (level F e m).submoduleOf C)
    (G := fun m => (level F e m).submoduleOf (cocycles f l))
    (V' := fun m => LinearMap.range (h.cohomologyPart (l - 1) m))
    (fun m => h.symbolClass (l - 1) m ∘ₗ LinearMap.codRestrict _
      (Submodule.subtype _ ∘ₗ Submodule.subtype _) fun x => ⟨⟨x.2.1, x.2.2⟩, x.1.2⟩)
    (fun _ _ hm => Submodule.comap_mono (h.level_mono hm))
    (fun _ _ hm => Submodule.comap_mono (h.level_mono hm)) (fun a => h.exists_mem_level a.1)
    (h.iSupIndep_cohomologyPart (l - 1)) (fun m a ha => by
      obtain ⟨c, -, hc, hac⟩ := (h.symbolClass_eq_zero_iff _).1 ha
      have hc' : deriv f c ∈ C := by
        refine (?_ : component (R := A) (l - 1) (deriv f c) = deriv f c)
        rw [← hc, deriv_component, sub_add_cancel, component_component]
      exact ⟨a.1 - ⟨_, hc'⟩, hac, Subtype.ext ((map_sub _ _ _).trans
        ((congrArg _ (deriv_deriv hf c)).trans (sub_zero _)))⟩)
    (V := fun m => LinearMap.range (h.cohomologyPart l m)) (h.cocycleClass l)
    (fun m => h.cocycleClass_surjective hf hF l m) (fun m x hx => by
      obtain ⟨y, hy, _, ⟨c, hc, rfl⟩, hyx⟩ := Submodule.mem_sup.1 hx
      refine (h.symbolClass_eq_zero_iff _).2 ⟨c, hc, c.2, ?_⟩
      have h3 : y.1 + deriv f c = x.1.1 := congrArg Subtype.val hyx
      exact (sub_eq_of_eq_add h3.symm).symm ▸ hy)
  rw [h1] at h2
  have : Nonempty (Finset ℤ) := ⟨∅⟩
  refine Module.length_le_of_exists_mem
    (W := fun s : Finset ℤ => ⨆ j : s, LinearMap.range (h.cohomologyPart l j))
    (fun s t hst => iSup_le fun j => le_iSup_of_le ⟨j, Finset.mem_of_subset hst j.2⟩
      le_rfl) (fun x => ?_)
    fun s => (Module.length_iSup_le _).trans ?_
  · obtain ⟨s, hs⟩ := h.exists_sum_cohomologyPart x
    exact ⟨s, hs ▸ sum_mem fun m hm => Submodule.mem_iSup_of_mem (⟨m, hm⟩ : s) ⟨x, rfl⟩⟩
  · rw [Finset.sum_coe_sort s fun j => Module.length A (LinearMap.range (h.cohomologyPart l j))]
    exact h2 s

end HasSymbols

end Koszul

end
