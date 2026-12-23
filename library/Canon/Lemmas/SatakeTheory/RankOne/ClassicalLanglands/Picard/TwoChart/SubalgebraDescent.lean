import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChart.SemilinearMap

/-!
# Bundles on two charts descend to subalgebras

A bundle on two charts over `R` with two families of generators on each chart comes from every
subalgebra of `R` containing finitely many suitable elements, with both families generating the
descended bundle.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_descend_subalgebra`.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- Over a semilinear map with spanning image every element becomes, after multiplication by a
power of `c`, a value, if the coefficients do. -/
theorem exists_pow_smul_mem_range {A₀ A M₀ M : Type u} [CommRing A₀] [CommRing A]
    [AddCommGroup M₀] [Module A₀ M₀] [AddCommGroup M] [Module A M] {r : A₀ →+* A} {c : A}
    (hc : c ∈ Set.range r) (hpow : ∀ a, ∃ n : ℕ, c ^ n * a ∈ Set.range r) (h : M₀ →+ M)
    (hh : ∀ a x, h (a • x) = r a • h x) (hspan : Submodule.span A (Set.range h) = ⊤) (m : M) :
    ∃ n : ℕ, c ^ n • m ∈ Set.range h := by
  obtain ⟨t, rfl⟩ := hc
  have hm : m ∈ Submodule.span A (Set.range h) := hspan ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem m hm => exact ⟨0, by simpa using hm⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, p, hp⟩ := hx
    obtain ⟨n', q, hq⟩ := hy
    exact ⟨n + n', t ^ n' • p + t ^ n • q, by
      rw [map_add, hh, hh, map_pow, map_pow, hp, hq, smul_smul, smul_smul, smul_add, pow_add,
        mul_comm (r t ^ n') (r t ^ n)]⟩
  | smul a x _ hx =>
    obtain ⟨n, p, hp⟩ := hx
    obtain ⟨n', b, hb⟩ := hpow a
    exact ⟨n + n', b • p, by rw [hh, hb, hp, smul_smul, smul_smul, pow_add]; congr 1; ring⟩

/-- Finitely many functions on a chart are defined over all subalgebras containing finitely many
suitable parameters. -/
theorem exists_finset_subset_range (A : Type u) [CommRing A] [Algebra k A]
    (s : Finset (R ⊗[k] A)) : ∃ W : Finset R, ∀ S : Subalgebra k R, (W : Set R) ⊆ S →
      (s : Set (R ⊗[k] A)) ⊆ Set.range (paramMap S.val A).toRingHom := by
  obtain ⟨S₀, ⟨W, rfl⟩, hS₀⟩ := BunG.exists_fg_subset_range A s
  exact ⟨W, fun S hS => hS₀ S (Algebra.adjoin_le hS)⟩

namespace Bundle

/-- **A bundle on two charts descends to every large enough subalgebra**, with two families of
generators on each chart generating the descended bundle. -/
theorem exists_descend_subalgebra (L : C.Bundle R) (T₀ U₀ : Finset L.M₀) (T₁ U₁ : Finset L.M₁)
    (hT₀ : Submodule.span (R ⊗[k] C.A₀) (T₀ : Set L.M₀) = ⊤)
    (hU₀ : Submodule.span (R ⊗[k] C.A₀) (U₀ : Set L.M₀) = ⊤)
    (hT₁ : Submodule.span (R ⊗[k] C.A₁) (T₁ : Set L.M₁) = ⊤)
    (hU₁ : Submodule.span (R ⊗[k] C.A₁) (U₁ : Set L.M₁) = ⊤) :
    ∃ W : Finset R, ∀ S : Subalgebra k R, (W : Set R) ⊆ S →
      ∃ (L' : C.Bundle S) (G : SemilinearMap S.val L' L),
        ((T₀ : Set L.M₀) ⊆ Set.range G.map₀ ∧ (U₀ : Set L.M₀) ⊆ Set.range G.map₀) ∧
        ((T₁ : Set L.M₁) ⊆ Set.range G.map₁ ∧ (U₁ : Set L.M₁) ⊆ Set.range G.map₁) ∧
        (Submodule.span (S ⊗[k] C.A₀) (G.map₀ ⁻¹' (T₀ : Set L.M₀)) = ⊤ ∧
          Submodule.span (S ⊗[k] C.A₀) (G.map₀ ⁻¹' (U₀ : Set L.M₀)) = ⊤) ∧
        (Submodule.span (S ⊗[k] C.A₁) (G.map₁ ⁻¹' (T₁ : Set L.M₁)) = ⊤ ∧
          Submodule.span (S ⊗[k] C.A₁) (G.map₁ ⁻¹' (U₁ : Set L.M₁)) = ⊤) := by
  classical
  obtain ⟨s₀, hs₀⟩ := Module.Invertible.exists_descend T₀ U₀ hT₀ hU₀
  obtain ⟨s₁, hs₁⟩ := Module.Invertible.exists_descend T₁ U₁ hT₁ hU₁
  obtain ⟨s, hs⟩ := Module.Invertible.exists_descend (T₀.image L.ι₀) (T₁.image L.ι₁)
    (by rw [Finset.coe_image]; exact L.span_image_ι₀ hT₀)
    (by rw [Finset.coe_image]; exact L.span_image_ι₁ hT₁)
  obtain ⟨W₀, hW₀⟩ := exists_finset_subset_range C.A₀ s₀
  obtain ⟨W₁, hW₁⟩ := exists_finset_subset_range C.A₁ s₁
  obtain ⟨W, hW⟩ := exists_finset_subset_range C.A s
  refine ⟨W₀ ∪ W₁ ∪ W, fun S hS => ?_⟩
  simp only [Finset.coe_union, Set.union_subset_iff] at hS
  have hinj : Function.Injective S.val := Subtype.val_injective
  obtain ⟨N₀, _, _, f₀, hN₀, hf₀, if₀, hT₀f, hU₀f, hT₀s, hU₀s⟩ :=
    hs₀ _ (BunG.map_id_injective C.A₀ S.val hinj) (hW₀ S hS.1.1)
  obtain ⟨N₁, _, _, f₁, hN₁, hf₁, if₁, hT₁f, hU₁f, hT₁s, hU₁s⟩ :=
    hs₁ _ (BunG.map_id_injective C.A₁ S.val hinj) (hW₁ S hS.1.2)
  obtain ⟨N, _, _, f, hN, hf, if', hTf, hUf, hTs, hUs⟩ :=
    hs _ (BunG.map_id_injective C.A S.val hinj) (hW S hS.2)
  rw [Finset.coe_image] at hTf hUf hTs hUs
  obtain ⟨h₀, e₀, l₀, -⟩ := exists_semilinear_factor
    (σ := (paramMap S.val C.A).toRingHom.comp (C.res₀ S).toRingHom) (fun _ => rfl)
    (L.ι₀.toAddMonoidHom.comp f₀)
    (fun a x => (congrArg L.ι₀ (hf₀ a x)).trans ((L.map_smul₀ _ _).trans
      (congrArg (· • L.ι₀ (f₀ x)) (paramMap_res₀ S.val a).symm)))
    f hf if' hT₀s (fun x hx => hTf ⟨f₀ x, hx, rfl⟩)
  obtain ⟨h₁, e₁, l₁, -⟩ := exists_semilinear_factor
    (σ := (paramMap S.val C.A).toRingHom.comp (C.res₁ S).toRingHom) (fun _ => rfl)
    (L.ι₁.toAddMonoidHom.comp f₁)
    (fun a x => (congrArg L.ι₁ (hf₁ a x)).trans ((L.map_smul₁ _ _).trans
      (congrArg (· • L.ι₁ (f₁ x)) (paramMap_res₁ S.val a).symm)))
    f hf if' hT₁s (fun x hx => hUf ⟨f₁ x, hx, rfl⟩)
  have hh₀ : Submodule.span (S ⊗[k] C.A) (Set.range h₀) = ⊤ :=
    top_unique (hTs.ge.trans (Submodule.span_mono fun m hm => by
      obtain ⟨t, ht, htm⟩ := hm
      obtain ⟨x, rfl⟩ := hT₀f ht
      exact ⟨x, if' ((e₀ x).trans htm)⟩))
  have hh₁ : Submodule.span (S ⊗[k] C.A) (Set.range h₁) = ⊤ :=
    top_unique (hUs.ge.trans (Submodule.span_mono fun m hm => by
      obtain ⟨t, ht, htm⟩ := hm
      obtain ⟨x, rfl⟩ := hT₁f ht
      exact ⟨x, if' ((e₁ x).trans htm)⟩))
  let _ := Module.compHom N₀ (algebraMap S (S ⊗[k] C.A₀))
  let _ := Module.compHom N₁ (algebraMap S (S ⊗[k] C.A₁))
  let _ := Module.compHom N (algebraMap S (S ⊗[k] C.A))
  have : IsScalarTower S (S ⊗[k] C.A₀) N₀ :=
    ⟨fun r a x => by rw [Algebra.smul_def r a, mul_smul]; rfl⟩
  have : IsScalarTower S (S ⊗[k] C.A₁) N₁ :=
    ⟨fun r a x => by rw [Algebra.smul_def r a, mul_smul]; rfl⟩
  have : IsScalarTower S (S ⊗[k] C.A) N :=
    ⟨fun r a x => by rw [Algebra.smul_def r a, mul_smul]; rfl⟩
  let L' : C.Bundle S :=
    { M₀ := N₀
      M₁ := N₁
      M := N
      ι₀ :=
        { toFun := h₀
          map_add' := map_add h₀
          map_smul' := fun r x => (l₀ _ x).trans
            (congrArg (· • h₀ x) ((C.res₀ S).commutes r)) }
      ι₁ :=
        { toFun := h₁
          map_add' := map_add h₁
          map_smul' := fun r x => (l₁ _ x).trans
            (congrArg (· • h₁ x) ((C.res₁ S).commutes r)) }
      map_smul₀ := l₀
      map_smul₁ := l₁
      injective₀ := fun x y hxy => if₀ (L.injective₀ (by
        have h := congrArg f hxy
        exact (e₀ x).symm.trans (h.trans (e₀ y))))
      injective₁ := fun x y hxy => if₁ (L.injective₁ (by
        have h := congrArg f hxy
        exact (e₁ x).symm.trans (h.trans (e₁ y))))
      exists_pow₀ := fun m => by
        obtain ⟨n, hn⟩ := exists_pow_smul_mem_range (r := (C.res₀ S).toRingHom)
          (c := (C.coord S : S ⊗[k] C.A)) ⟨_, C.res₀_tmul_t S⟩
          (fun a => C.exists_pow_res₀ S a) h₀ l₀ hh₀ m
        exact ⟨n, hn⟩
      exists_pow₁ := fun m => by
        obtain ⟨n, hn⟩ := exists_pow_smul_mem_range (r := (C.res₁ S).toRingHom)
          (c := (↑(C.coord S)⁻¹ : S ⊗[k] C.A)) ⟨_, C.res₁_tmul_s S⟩
          (fun a => C.exists_pow_res₁ S a) h₁ l₁ hh₁ m
        exact ⟨n, hn⟩ }
  exact ⟨L', {
    map₀ := f₀
    map₁ := f₁
    map := f
    map_smul₀ := hf₀
    map_smul₁ := hf₁
    map_smul := hf
    map_ι₀ := e₀
    map_ι₁ := e₁
    span₀ := top_unique (hT₀ ▸ Submodule.span_mono hT₀f)
    span₁ := top_unique (hT₁ ▸ Submodule.span_mono hT₁f) },
    ⟨hT₀f, hU₀f⟩, ⟨hT₁f, hU₁f⟩, ⟨hT₀s, hU₀s⟩, hT₁s, hU₁s⟩

end Bundle

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve
