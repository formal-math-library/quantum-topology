import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Compactly generated topologies and quotient maps

The compactly generated topology of a space `Y` is the finest topology for which every continuous
map from a compact Hausdorff space to `Y` stays continuous.  This file collects what is needed to
work with quotients of such topologies: maps from compactly generated spaces into `Y` are
continuous for the compactly generated topology of `Y`, a compactly generated space is a quotient
of a disjoint union of compact Hausdorff spaces, and a function of a point and a finite family of
points of a quotient is continuous along compact Hausdorff spaces as soon as it is so along the
families that lift through the quotient map.  A continuous finite family of points of a disjoint
union stays, near every point, in fixed summands.
-/

universe u v w

open Topology TopologicalSpace

/-- A continuous map from a compact Hausdorff space to `Y` is continuous for the compactly
generated topology of `Y`. -/
theorem continuous_compactlyGenerated_of_compHaus {Y : Type w} [t : TopologicalSpace Y]
    (S : CompHaus.{u}) (g : C(S, Y)) : Continuous[_, compactlyGenerated.{u} Y] g := by
  have hF : Continuous[_, compactlyGenerated.{u} Y]
      (fun x : (Σ i : (S : CompHaus.{u}) × C(S, Y), (i.1 : Type u)) => x.1.2 x.2) :=
    continuous_coinduced_rng
  have hσ := continuous_sigmaMk
    (σ := fun i : (S : CompHaus.{u}) × C(S, Y) => (i.1 : Type u)) (i := ⟨S, g⟩)
  let _ : TopologicalSpace Y := compactlyGenerated.{u} Y
  exact hF.comp hσ

/-- A continuous map from a compactly generated space to `Y` is continuous for the compactly
generated topology of `Y`. -/
theorem continuous_compactlyGenerated_of_continuous {A : Type v} {Y : Type w}
    [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A] [t : TopologicalSpace Y] {f : A → Y}
    (hf : Continuous f) : Continuous[_, compactlyGenerated.{u} Y] f :=
  @continuous_from_uCompactlyGeneratedSpace A Y _ (compactlyGenerated.{u} Y) _ f fun S g =>
    continuous_compactlyGenerated_of_compHaus S ⟨f ∘ g, hf.comp g.continuous⟩

/-- The compactly generated topology of `Y` is finer than the topology of `Y`. -/
theorem continuous_id_of_compactlyGenerated (Y : Type w) [t : TopologicalSpace Y] :
    Continuous[compactlyGenerated.{u} Y, t] id :=
  continuous_from_compactlyGenerated id fun _ g => g.continuous

/-- A continuous map is continuous for the compactly generated topologies. -/
theorem continuous_compactlyGenerated_map {Y : Type v} {Z : Type w} [tY : TopologicalSpace Y]
    [tZ : TopologicalSpace Z] {f : Y → Z} (hf : Continuous f) :
    Continuous[compactlyGenerated.{u} Y, compactlyGenerated.{u} Z] f :=
  @continuous_from_compactlyGenerated Y Z _ (compactlyGenerated.{u} Z) f fun S g =>
    continuous_compactlyGenerated_of_compHaus S ⟨f ∘ g, hf.comp g.continuous⟩

/-- A space with its compactly generated topology is compactly generated. -/
theorem uCompactlyGeneratedSpace_compactlyGenerated (Y : Type w) [t : TopologicalSpace Y] :
    @UCompactlyGeneratedSpace.{u} Y (compactlyGenerated.{u} Y) :=
  @uCompactlyGeneratedSpace_of_continuous_maps Y (compactlyGenerated.{u} Y) fun {_} _ f hf =>
    continuous_from_compactlyGenerated f fun S g =>
      hf S (@ContinuousMap.mk S Y _ (compactlyGenerated.{u} Y) g
        (continuous_compactlyGenerated_of_compHaus S g))

/-- A compactly generated space is a quotient of the disjoint union of the compact Hausdorff
spaces that map to it. -/
theorem isQuotientMap_sigma_compHaus (A : Type w) [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] :
    IsQuotientMap fun x : (Σ i : (S : CompHaus.{u}) × C(S, A), (i.1 : Type u)) => x.1.2 x.2 :=
  ⟨⟨eq_compactlyGenerated.{u}⟩, fun a =>
    ⟨⟨⟨CompHaus.of PUnit.{u + 1}, ContinuousMap.const _ a⟩, PUnit.unit⟩, rfl⟩⟩

/-- A continuous family of `k` points of a disjoint union stays, near every point `s₀`, in the
summands of its value at `s₀`, and is given there by continuous maps to these summands. -/
theorem exists_continuous_sigma_lift {ι : Type*} {E : ι → Type*} [∀ j, TopologicalSpace (E j)]
    {S : Type*} [TopologicalSpace S] {k : ℕ} {a : S → Fin k → Σ j, E j} (ha : Continuous a)
    (s₀ : S) :
    ∃ r : ∀ i, S → E (a s₀ i).1, (∀ i, Continuous (r i)) ∧
      ∀ᶠ s in 𝓝 s₀, ∀ i, a s i = ⟨(a s₀ i).1, r i s⟩ := by
  classical
  have hρ : ∀ (j : ι) (d : E j),
      Continuous fun t : Σ j, E j => if h : t.1 = j then (h ▸ t.2 : E j) else d := by
    intro j d
    refine continuous_sigma_iff.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj
      simpa only [dite_true] using continuous_id'
    · simpa only [hj, dite_false] using continuous_const
  have hmk : ∀ (t : Σ j, E j) (j : ι) (h : t.1 = j), t = ⟨j, h ▸ t.2⟩ := by
    rintro ⟨j', x⟩ j rfl
    rfl
  refine ⟨fun i s => if h : (a s i).1 = (a s₀ i).1 then h ▸ (a s i).2 else (a s₀ i).2,
    fun i => (hρ _ _).comp ((continuous_apply i).comp ha), ?_⟩
  have hopen : ∀ i, ∀ᶠ s in 𝓝 s₀, (a s i).1 = (a s₀ i).1 := fun i => by
    have h : IsOpen {t : Σ j, E j | t.1 = (a s₀ i).1} :=
      isOpen_sigma_iff.2 fun j' => by
        exact isOpen_const (p := j' = (a s₀ i).1)
    exact (h.preimage ((continuous_apply i).comp ha)).mem_nhds rfl
  filter_upwards [Filter.eventually_all.2 hopen] with s hs i
  rw [dif_pos (hs i)]
  exact hmk _ _ (hs i)

/-- Let `q : A → B` be a quotient map from a compactly generated space, and let `Φ` be a function
of a point of `W` and a family of `k` points of `B`.  If `Φ` is continuous along every pair of
continuous maps from a compact Hausdorff space to `W` and to the families of `k` points of `A`,
then it is continuous along every pair of continuous maps from a compact Hausdorff space to `W`
and to the families of `k` points of `B`. -/
theorem Topology.IsQuotientMap.continuous_comp_of_lift {A B : Type u} {W : Type v} {T : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W] [TopologicalSpace T]
    [UCompactlyGeneratedSpace.{u} A] {q : A → B} (hq : IsQuotientMap q) {k : ℕ}
    (Φ : W → (Fin k → B) → T)
    (h : ∀ (S : CompHaus.{u}) (g : S → W) (a : S → Fin k → A), Continuous g → Continuous a →
      Continuous fun s => Φ (g s) fun i => q (a s i))
    (S : CompHaus.{u}) (g : S → W) (b : S → Fin k → B) (hg : Continuous g) (hb : Continuous b) :
    Continuous fun s => Φ (g s) (b s) := by
  have key : ∀ (m : ℕ) (S : CompHaus.{u}) (g : S → W) (b : S → Fin k → B), Continuous g →
      Continuous b → (∀ i : Fin k, m ≤ i → ∃ a : S → A, Continuous a ∧ ∀ s, b s i = q (a s)) →
      Continuous fun s => Φ (g s) (b s) := by
    intro m
    induction m with
    | zero =>
      intro S g b hg hb hl
      choose a ha hab using fun i => hl i (Nat.zero_le _)
      have hb' : b = fun s i => q (a i s) := funext fun s => funext fun i => hab i s
      rw [hb']
      exact h S g (fun s i => a i s) hg (continuous_pi ha)
    | succ m ih =>
      intro S g b hg hb hl
      by_cases hm : m < k
      · let Ψ : B × S → T := fun x => Φ (g x.2) (Function.update (b x.2) ⟨m, hm⟩ x.1)
        have hΨ : Continuous Ψ := by
          refine (hq.comp (isQuotientMap_sigma_compHaus.{u} A)).continuous_lift_prod_left ?_
          rw [← (Homeomorph.sigmaProdDistrib (Y := S)).symm.comp_continuous_iff']
          refine continuous_sigma_iff.2 fun K => ?_
          refine ih (CompHaus.of (K.1 × S)) (fun x => g x.2)
            (fun x => Function.update (b x.2) ⟨m, hm⟩ (q (K.2 x.1))) (hg.comp continuous_snd)
            ((hb.comp continuous_snd).update _ (hq.continuous.comp
              (K.2.continuous.comp continuous_fst))) fun i hi => ?_
          rcases eq_or_ne i ⟨m, hm⟩ with rfl | hne
          · exact ⟨fun x => K.2 x.1, K.2.continuous.comp continuous_fst, fun x => by
              simp only [Function.update_self]⟩
          · obtain ⟨a, ha, hab⟩ := hl i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h =>
              hne (Fin.ext h.symm)))
            exact ⟨fun x => a x.2, ha.comp continuous_snd, fun x => by
              simp only [Function.update_of_ne hne, hab]⟩
        have hcomp : (fun s => Φ (g s) (b s)) = Ψ ∘ fun s => (b s ⟨m, hm⟩, s) := by
          funext s
          simp only [Ψ, Function.comp_apply, Function.update_eq_self]
        rw [hcomp]
        exact hΨ.comp (((continuous_apply _).comp hb).prodMk continuous_id)
      · exact ih S g b hg hb fun i hi => absurd (lt_of_le_of_lt hi i.2) hm
  exact key k S g b hg hb fun i hi => absurd i.2 (not_lt.2 hi)
