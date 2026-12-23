import Canon.Lemmas.Analysis.SmoothExtensions
import Canon.Lemmas.Manifold.BoxBundle

/-!
# Families of sets over products of intervals

A family of subsets of a normed space over a product of intervals, each of which is the line or the
half-open interval from `0` to `1`, is a product if it is one near every point of the base.

## Main definitions

* `BoxBundle.IsProductOver X X' F F' B τ σ`: over `B` the family `X` is the product with `F`.

## Main results

* `BoxBundle.exists_isProductOver`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BoxBundle

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Over the set `B` the family `X` of sets with parts `X'` is the product with the set `F` with the
part `F'`, by the map `τ` to the fibre and the map `σ` from the product. -/
structure IsProductOver (X X' : Set (V × (ι → ℝ))) (F F' : Set V) (B : Set (ι → ℝ))
    (τ σ : V × (ι → ℝ) → V) : Prop where
  extendsOn : ExtendsSmoothlyOn τ {z ∈ X | z.2 ∈ B}
  extendsOn_symm : ExtendsSmoothlyOn σ (F ×ˢ B)
  mapsTo : ∀ z ∈ X, z.2 ∈ B → τ z ∈ F ∧ σ (τ z, z.2) = z.1 ∧ (τ z ∈ F' ↔ z ∈ X')
  mapsTo_symm : ∀ y ∈ F, ∀ x ∈ B, (σ (y, x), x) ∈ X ∧ τ (σ (y, x), x) = y

/-- **A family of sets over a product of intervals that is locally a product is a product.** -/
theorem exists_isProductOver {X X' : Set (V × (ι → ℝ))} {F F' : Set V} {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected) (hE : ∀ i, ∃ l u V r, IsExhaustion (I i) l u V r)
    (h : ∀ x ∈ univ.pi I, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ τ σ, IsProductOver X X' F F' (U ∩ univ.pi I) τ σ) :
    ∃ τ σ, IsProductOver X X' F F' (univ.pi I) τ σ := by
  classical
  let B := univ.pi I
  -- the fibres, with the model outside the base
  let f : (ι → ℝ) → Set V := fun x => if x ∈ B then {y | (y, x) ∈ X} else F
  let f' : (ι → ℝ) → Set V := fun x => if x ∈ B then {y | (y, x) ∈ X'} else F'
  have hf : ∀ x ∈ B, f x = {y | (y, x) ∈ X} := fun x hx => if_pos hx
  have hf' : ∀ x ∈ B, f' x = {y | (y, x) ∈ X'} := fun x hx => if_pos hx
  let E : (ι → ℝ) → Type _ := fun x => {e : f x ≃ F // ∀ y, (e y : V) ∈ F' ↔ (y : V) ∈ f' x}
  let m : ∀ {y x}, E y → E y → E x → E x := fun {_ _} a b c =>
    ⟨c.1.trans (b.1.symm.trans a.1), fun y => by
      rw [← c.2 y, Equiv.trans_apply, Equiv.trans_apply, a.2, ← b.2, Equiv.apply_symm_apply]⟩
  let fwd : (∀ x, E x) → V × (ι → ℝ) → V := fun a z =>
    if h : z.1 ∈ f z.2 then (a z.2).1 ⟨z.1, h⟩ else 0
  let bwd : (∀ x, E x) → V × (ι → ℝ) → V := fun a z =>
    if h : z.1 ∈ F then (a z.2).1.symm ⟨z.1, h⟩ else 0
  let T : Set (ι → ℝ) → (∀ x, E x) → Prop := fun U a =>
    ExtendsSmoothlyOn (fwd a) {z | z.1 ∈ f z.2 ∧ z.2 ∈ U ∩ B} ∧
      ExtendsSmoothlyOn (bwd a) (F ×ˢ (U ∩ B))
  have hfwd : ∀ (a : ∀ x, E x) x (y : f x), fwd a (y, x) = (a x).1 y := fun a x y => dif_pos y.2
  have hbwd : ∀ (a : ∀ x, E x) x (y : F), bwd a (y, x) = (a x).1.symm y := fun a x y => dif_pos y.2
  have hsnd : ∀ {S : Set (V × (ι → ℝ))}, ExtendsSmoothlyOn (fun z : V × (ι → ℝ) => z.2) S :=
    fun {S} => .of_contDiff contDiff_snd S
  have hT : IsTrivialisation m B T := by
    refine ⟨fun a b => Subtype.ext (Equiv.ext fun y => ?_), fun {U a} hU h => ?_,
      fun {U V' W a b ρ} hW ha hb hρ hρB hρW hWV => ?_⟩
    · simp [m]
    · refine ⟨ExtendsSmoothlyOn.of_local fun z hz => ?_, ExtendsSmoothlyOn.of_local fun z hz => ?_⟩
      · obtain ⟨V', hV', hzV, b, hb, hab⟩ := h z.2 hz.2
        refine ⟨Prod.snd ⁻¹' V', (hV'.preimage continuous_snd).mem_nhds hzV, fwd b,
          hb.1.mono fun w hw => ⟨hw.1.1, hw.2, hw.1.2.2⟩, fun w hw => ?_⟩
        exact congrArg (fun e : E w.2 => if h : w.1 ∈ f w.2 then (e.1 ⟨w.1, h⟩ : V) else 0)
          (hab w.2 ⟨hw.2, hw.1.2.2⟩)
      · obtain ⟨V', hV', hzV, b, hb, hab⟩ := h z.2 hz.2
        refine ⟨Prod.snd ⁻¹' V', (hV'.preimage continuous_snd).mem_nhds hzV, bwd b,
          hb.2.mono fun w hw => ⟨hw.1.1, hw.2, hw.1.2.2⟩, fun w hw => ?_⟩
        exact congrArg (fun e : E w.2 => if h : w.1 ∈ F then (e.1.symm ⟨w.1, h⟩ : V) else 0)
          (hab w.2 ⟨hw.2, hw.1.2.2⟩)
    · have hρ2 : ∀ {S : Set (V × (ι → ℝ))},
          ExtendsSmoothlyOn (fun z : V × (ι → ℝ) => ρ z.2) S := fun {S} =>
        .of_contDiff (hρ.comp contDiff_snd) S
      constructor
      · have h1 : ExtendsSmoothlyOn (fwd b) {z | z.1 ∈ f z.2 ∧ z.2 ∈ W ∩ B} :=
          hb.1.mono fun z hz => ⟨hz.1, hWV hz.2, hz.2.2⟩
        have h2 : ExtendsSmoothlyOn (fun z => bwd b (fwd b z, ρ z.2))
            {z | z.1 ∈ f z.2 ∧ z.2 ∈ W ∩ B} :=
          hb.2.comp (h1.prodMk hρ2) fun z hz => by
            refine ⟨?_, (hρW hz.2).2, hρB hz.2.2⟩
            have := hfwd b z.2 ⟨z.1, hz.1⟩
            exact this ▸ Subtype.coe_prop _
        have h3 : ExtendsSmoothlyOn (fun z => fwd a (bwd b (fwd b z, ρ z.2), ρ z.2))
            {z | z.1 ∈ f z.2 ∧ z.2 ∈ W ∩ B} :=
          ha.1.comp (h2.prodMk hρ2) fun z hz => by
            refine ⟨?_, (hρW hz.2).1, hρB hz.2.2⟩
            have h4 := hfwd b z.2 ⟨z.1, hz.1⟩
            have h5 := hbwd b (ρ z.2) ((b z.2).1 ⟨z.1, hz.1⟩)
            rw [← h4] at h5
            exact h5 ▸ Subtype.coe_prop _
        refine h3.congr fun z hz => ?_
        have h4 := hfwd b z.2 ⟨z.1, hz.1⟩
        have h5 := hbwd b (ρ z.2) ((b z.2).1 ⟨z.1, hz.1⟩)
        have h6 := hfwd a (ρ z.2) ((b (ρ z.2)).1.symm ((b z.2).1 ⟨z.1, hz.1⟩))
        rw [← h4] at h5
        rw [← h5] at h6
        exact (hfwd (fun x => m (a (ρ x)) (b (ρ x)) (b x)) z.2 ⟨z.1, hz.1⟩).trans h6.symm
      · have h1 : ExtendsSmoothlyOn (fun z => bwd a (z.1, ρ z.2)) (F ×ˢ (W ∩ B)) :=
          ha.2.comp ((ExtendsSmoothlyOn.of_contDiff contDiff_fst _).prodMk hρ2) fun z hz =>
            ⟨hz.1, (hρW hz.2).1, hρB hz.2.2⟩
        have h4 : ∀ z ∈ F ×ˢ (W ∩ B), ∃ y : f (ρ z.2), bwd a (z.1, ρ z.2) = y ∧
            ∃ y' : F, fwd b (bwd a (z.1, ρ z.2), ρ z.2) = y' ∧
              bwd (fun x => m (a (ρ x)) (b (ρ x)) (b x)) z =
                bwd b (fwd b (bwd a (z.1, ρ z.2), ρ z.2), z.2) := fun z hz => by
          have e1 := hbwd a (ρ z.2) ⟨z.1, hz.1⟩
          have e2 := hfwd b (ρ z.2) ((a (ρ z.2)).1.symm ⟨z.1, hz.1⟩)
          rw [← e1] at e2
          have e3 := hbwd b z.2 ((b (ρ z.2)).1 ((a (ρ z.2)).1.symm ⟨z.1, hz.1⟩))
          rw [← e2] at e3
          exact ⟨_, e1, _, e2,
            (hbwd (fun x => m (a (ρ x)) (b (ρ x)) (b x)) z.2 ⟨z.1, hz.1⟩).trans e3.symm⟩
        have h2 : ExtendsSmoothlyOn (fun z => fwd b (bwd a (z.1, ρ z.2), ρ z.2)) (F ×ˢ (W ∩ B)) :=
          hb.1.comp (h1.prodMk hρ2) fun z hz => by
            obtain ⟨y, hy, -⟩ := h4 z hz
            exact ⟨hy ▸ y.2, (hρW hz.2).2, hρB hz.2.2⟩
        refine (hb.2.comp (h2.prodMk hsnd) fun z hz => ?_).congr fun z hz => ?_
        · obtain ⟨-, -, y, hy, -⟩ := h4 z hz
          exact ⟨hy ▸ y.2, hWV hz.2, hz.2.2⟩
        · obtain ⟨-, -, -, -, hy⟩ := h4 z hz
          exact hy
  -- a product structure gives isomorphisms of the fibres
  have hmk : ∀ {U τ σ}, IsProductOver X X' F F' U τ σ → ∀ x ∈ U, x ∈ B → ∃ e : E x,
      (∀ y, (e.1 y : V) = τ (y, x)) ∧ ∀ y, (e.1.symm y : V) = σ (y, x) := by
    intro U τ σ hp x hx hxB
    have hX : ∀ y : f x, ((y : V), x) ∈ X := fun y => (hf x hxB).le y.2
    refine ⟨⟨⟨fun y => ⟨τ (y, x), (hp.mapsTo _ (hX y) hx).1⟩,
      fun y => ⟨σ (y, x), (hf x hxB).ge (hp.mapsTo_symm y y.2 x hx).1⟩,
      fun y => Subtype.ext (hp.mapsTo _ (hX y) hx).2.1,
      fun y => Subtype.ext (hp.mapsTo_symm y y.2 x hx).2⟩, fun y => ?_⟩, fun _ => rfl, fun _ => rfl⟩
    exact (hp.mapsTo _ (hX y) hx).2.2.trans (Iff.of_eq (congrArg (_ ∈ ·) (hf' x hxB).symm))
  have hne : ∀ x, Nonempty (E x) := fun x => by
    by_cases hx : x ∈ B
    · obtain ⟨U, -, hxU, τ, σ, hp⟩ := h x hx
      exact ⟨(hmk hp x ⟨hxU, hx⟩ hx).choose⟩
    · exact ⟨⟨Equiv.setCongr (if_neg hx), fun y => Iff.of_eq (congrArg (_ ∈ ·) (if_neg hx).symm)⟩⟩
  obtain ⟨a, ha⟩ := hT.exists_univ hI hE fun x hx => by
    obtain ⟨U, hU, hxU, τ, σ, hp⟩ := h x hx
    choose e he he' using hmk hp
    have hX : ∀ {z : V × (ι → ℝ)}, z.1 ∈ f z.2 → z.2 ∈ B → z ∈ X := fun h hB => (hf _ hB).le h
    let a : ∀ x, E x := fun x => if hx : x ∈ U ∩ B then e x hx hx.2 else (hne x).some
    have ha : ∀ x (hx : x ∈ U ∩ B), a x = e x hx hx.2 := fun x hx => dif_pos hx
    refine ⟨U, a, hU, singleton_subset_iff.2 hxU, (hp.extendsOn.mono fun z hz =>
      ⟨hX hz.1 hz.2.2, hz.2⟩).congr fun z hz => ?_, hp.extendsOn_symm.congr fun z hz => ?_⟩
    · have e1 := hfwd a z.2 ⟨z.1, hz.1⟩
      rw [ha z.2 hz.2] at e1
      exact e1.trans (he z.2 hz.2 hz.2.2 _)
    · have e1 := hbwd a z.2 ⟨z.1, hz.1⟩
      rw [ha z.2 hz.2] at e1
      exact e1.trans (he' z.2 hz.2 hz.2.2 _)
  have hX : ∀ {z : V × (ι → ℝ)}, z ∈ X → z.2 ∈ B → z.1 ∈ f z.2 := fun h hB => (hf _ hB).ge h
  refine ⟨fwd a, bwd a, ha.1.mono fun z hz => ⟨hX hz.1 hz.2, trivial, hz.2⟩,
    ha.2.mono fun z hz => ⟨hz.1, trivial, hz.2⟩, fun z hz hB => ?_, fun y hy x hx => ?_⟩
  · have e1 := hfwd a z.2 ⟨z.1, hX hz hB⟩
    have e2 := hbwd a z.2 ((a z.2).1 ⟨z.1, hX hz hB⟩)
    rw [← e1] at e2
    refine ⟨e1 ▸ Subtype.coe_prop _, e2.trans (by simp), ?_⟩
    have e3 := (a z.2).2 ⟨z.1, hX hz hB⟩
    rw [← e1] at e3
    exact e3.trans (Iff.of_eq (congrArg (z.1 ∈ ·) (hf' z.2 hB)))
  · have e1 := hbwd a x ⟨y, hy⟩
    have e2 := hfwd a x ((a x).1.symm ⟨y, hy⟩)
    rw [← e1] at e2
    exact ⟨(hf x hx).le (e1 ▸ Subtype.coe_prop _ : bwd a (y, x) ∈ f x), e2.trans (by simp)⟩

end BoxBundle

end
