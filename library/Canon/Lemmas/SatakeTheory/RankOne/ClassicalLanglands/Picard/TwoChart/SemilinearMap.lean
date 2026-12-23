import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Iso
import Canon.Lemmas.RingTheory.InvertibleSubringDescent
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.PointsDescend.Family

/-!
# Maps of bundles on two charts over a change of parameters

A map from a bundle over `R` to a bundle over `R'` along `R → R'` consists of semilinear maps on
the two charts and the overlap whose images generate, so it identifies the target with the
change of base of the source.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.SemilinearMap`.

## Main results

* `TwoChartCurve.Bundle.SemilinearMap.injective`: maps over injective maps are injective.
* `TwoChartCurve.Bundle.SemilinearMap.exists_factor`: factorisations through descended bundles.
* `TwoChartCurve.Bundle.exists_semilinearMap_of_ker_eq`: bundles with generators having the same
  relations on the overlap are isomorphic.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard

/-- A semilinear map sending generators into the range of an injective semilinear map factors
through it, semilinearly; the factorisation has spanning image if the preimages of the images of
the generators do. -/
theorem exists_semilinear_factor {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {σ : A →+* B} {τ : A →+* D} {j : D →+* B} (hτ : ∀ a, j (τ a) = σ a) {M N P : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [AddCommGroup P] [Module D P]
    (f : M →+ N) (hf : ∀ a x, f (a • x) = σ a • f x) (g : P →+ N)
    (hg : ∀ d y, g (d • y) = j d • g y) (hinj : Function.Injective g) {s : Set M}
    (hs : Submodule.span A s = ⊤) (hr : ∀ x ∈ s, f x ∈ Set.range g) :
    ∃ h : M →+ P, (∀ x, g (h x) = f x) ∧ (∀ a x, h (a • x) = τ a • h x) ∧
      (Submodule.span D (g ⁻¹' (f '' s)) = ⊤ → Submodule.span D (Set.range h) = ⊤) := by
  have hex : ∀ x, f x ∈ Set.range g := fun x => by
    have hx : x ∈ Submodule.span A s := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact hr x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by rw [map_add, map_add, hv, hw]⟩
    | smul a x _ hx =>
      obtain ⟨v, hv⟩ := hx
      exact ⟨τ a • v, by rw [hg, hf, hv, hτ]⟩
  choose h hh using hex
  refine ⟨AddMonoidHom.mk' h fun x y => hinj (by rw [map_add, hh, hh, hh, map_add]), hh,
    fun a x => hinj ?_, fun hspan => top_unique (hspan.ge.trans (Submodule.span_mono ?_))⟩
  · change g (h (a • x)) = g (τ a • h x)
    rw [hh, hg, hh, hf, hτ]
  · rintro y ⟨x, -, hx⟩
    exact ⟨x, hinj ((hh x).trans hx)⟩

namespace TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

/-- A change of parameters on the functions of a chart. -/
abbrev paramMap (σ : R →ₐ[k] R') (A : Type u) [CommRing A] [Algebra k A] :
    R ⊗[k] A →ₐ[k] R' ⊗[k] A :=
  Algebra.TensorProduct.map σ (AlgHom.id k A)

/-- Changes of parameters commute with restriction from the first chart. -/
theorem paramMap_res₀ (σ : R →ₐ[k] R') (a : R ⊗[k] C.A₀) :
    paramMap σ C.A (C.res₀ R a) = C.res₀ R' (paramMap σ C.A₀ a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Changes of parameters commute with restriction from the second chart. -/
theorem paramMap_res₁ (σ : R →ₐ[k] R') (a : R ⊗[k] C.A₁) :
    paramMap σ C.A (C.res₁ R a) = C.res₁ R' (paramMap σ C.A₁ a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

namespace Bundle

open _root_.ClassicalLanglands.Picard.TwoChartCurve.Bundle

/-- Generators on the first chart generate on the overlap. -/
theorem span_image_ι₀ (L : C.Bundle R) {s : Set L.M₀}
    (hs : Submodule.span (R ⊗[k] C.A₀) s = ⊤) :
    Submodule.span (R ⊗[k] C.A) (L.ι₀ '' s) = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  obtain ⟨n, p, hp⟩ := L.exists_pow₀ m
  have h : L.ι₀ p ∈ Submodule.span (R ⊗[k] C.A) (L.ι₀ '' s) := by
    clear hp
    have hx : p ∈ Submodule.span (R ⊗[k] C.A₀) s := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [L.map_smul₀]; exact Submodule.smul_mem _ _ hx
  rw [hp] at h
  exact (Submodule.smul_mem_iff_of_isUnit _ ((C.coord R).isUnit.pow n)).1 h

/-- Generators on the second chart generate on the overlap. -/
theorem span_image_ι₁ (L : C.Bundle R) {s : Set L.M₁}
    (hs : Submodule.span (R ⊗[k] C.A₁) s = ⊤) :
    Submodule.span (R ⊗[k] C.A) (L.ι₁ '' s) = ⊤ := by
  refine eq_top_iff.2 fun m _ => ?_
  obtain ⟨n, p, hp⟩ := L.exists_pow₁ m
  have h : L.ι₁ p ∈ Submodule.span (R ⊗[k] C.A) (L.ι₁ '' s) := by
    clear hp
    have hx : p ∈ Submodule.span (R ⊗[k] C.A₁) s := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [L.map_smul₁]; exact Submodule.smul_mem _ _ hx
  rw [hp] at h
  exact (Submodule.smul_mem_iff_of_isUnit _ ((C.coord R)⁻¹.isUnit.pow n)).1 h

/-- A map of bundles over a change of parameters: semilinear maps on the charts and the overlap
commuting with restriction, with spanning images on the charts. -/
structure SemilinearMap (σ : R →ₐ[k] R') (L : C.Bundle R) (L' : C.Bundle R') where
  /-- The map on the first chart. -/
  map₀ : L.M₀ →+ L'.M₀
  /-- The map on the second chart. -/
  map₁ : L.M₁ →+ L'.M₁
  /-- The map on the overlap. -/
  map : L.M →+ L'.M
  map_smul₀ : ∀ a p, map₀ (a • p) = paramMap σ C.A₀ a • map₀ p
  map_smul₁ : ∀ a p, map₁ (a • p) = paramMap σ C.A₁ a • map₁ p
  map_smul : ∀ a p, map (a • p) = paramMap σ C.A a • map p
  map_ι₀ : ∀ p, map (L.ι₀ p) = L'.ι₀ (map₀ p)
  map_ι₁ : ∀ p, map (L.ι₁ p) = L'.ι₁ (map₁ p)
  span₀ : Submodule.span (R' ⊗[k] C.A₀) (Set.range map₀) = ⊤
  span₁ : Submodule.span (R' ⊗[k] C.A₁) (Set.range map₁) = ⊤

namespace SemilinearMap

variable {σ : R →ₐ[k] R'} {L : C.Bundle R} {L' : C.Bundle R'} (G : SemilinearMap σ L L')

/-- The images span on the overlap. -/
theorem span_range : Submodule.span (R' ⊗[k] C.A) (Set.range G.map) = ⊤ := by
  refine top_unique (span_image_ι₀ L' G.span₀ ▸ Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨L.ι₀ p, G.map_ι₀ p⟩

/-- **A map over an injective map of parameters is injective.** -/
theorem injective (hσ : Function.Injective σ) :
    Function.Injective G.map₀ ∧ Function.Injective G.map₁ ∧ Function.Injective G.map :=
  ⟨Module.Invertible.injective_of_semilinear (σ := (paramMap σ C.A₀).toRingHom)
      (BunG.map_id_injective C.A₀ σ hσ) _ G.map_smul₀ G.span₀,
    Module.Invertible.injective_of_semilinear (σ := (paramMap σ C.A₁).toRingHom)
      (BunG.map_id_injective C.A₁ σ hσ) _ G.map_smul₁ G.span₁,
    Module.Invertible.injective_of_semilinear (σ := (paramMap σ C.A).toRingHom)
      (BunG.map_id_injective C.A σ hσ) _ G.map_smul G.span_range⟩

/-- The composite with an isomorphism. -/
def precompIso {L₁ : C.Bundle R} (e : Iso L₁ L) : SemilinearMap σ L₁ L' where
  map₀ := G.map₀.comp e.equiv₀.toLinearMap.toAddMonoidHom
  map₁ := G.map₁.comp e.equiv₁.toLinearMap.toAddMonoidHom
  map := G.map.comp e.equiv.toLinearMap.toAddMonoidHom
  map_smul₀ a p := (congrArg G.map₀ (e.equiv₀.map_smul a p)).trans (G.map_smul₀ a _)
  map_smul₁ a p := (congrArg G.map₁ (e.equiv₁.map_smul a p)).trans (G.map_smul₁ a _)
  map_smul a p := (congrArg G.map (e.equiv.map_smul a p)).trans (G.map_smul a _)
  map_ι₀ p := (congrArg G.map (e.equiv_ι₀ p)).trans (G.map_ι₀ _)
  map_ι₁ p := (congrArg G.map (e.equiv_ι₁ p)).trans (G.map_ι₁ _)
  span₀ := top_unique (G.span₀ ▸ Submodule.span_mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨e.equiv₀.symm x, congrArg G.map₀ (e.equiv₀.apply_symm_apply x)⟩))
  span₁ := top_unique (G.span₁ ▸ Submodule.span_mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨e.equiv₁.symm x, congrArg G.map₁ (e.equiv₁.apply_symm_apply x)⟩))

/-- The composite with an isomorphism of the target. -/
def postcompIso {L₂ : C.Bundle R'} (e : Iso L' L₂) : SemilinearMap σ L L₂ where
  map₀ := e.equiv₀.toLinearMap.toAddMonoidHom.comp G.map₀
  map₁ := e.equiv₁.toLinearMap.toAddMonoidHom.comp G.map₁
  map := e.equiv.toLinearMap.toAddMonoidHom.comp G.map
  map_smul₀ a p := (congrArg e.equiv₀ (G.map_smul₀ a p)).trans (e.equiv₀.map_smul _ _)
  map_smul₁ a p := (congrArg e.equiv₁ (G.map_smul₁ a p)).trans (e.equiv₁.map_smul _ _)
  map_smul a p := (congrArg e.equiv (G.map_smul a p)).trans (e.equiv.map_smul _ _)
  map_ι₀ p := (congrArg e.equiv (G.map_ι₀ p)).trans (e.equiv_ι₀ _)
  map_ι₁ p := (congrArg e.equiv (G.map_ι₁ p)).trans (e.equiv_ι₁ _)
  span₀ := (Set.range_comp e.equiv₀.toLinearMap G.map₀ ▸ Submodule.span_image _).trans (by
    rw [G.span₀, Submodule.map_top, LinearEquiv.range])
  span₁ := (Set.range_comp e.equiv₁.toLinearMap G.map₁ ▸ Submodule.span_image _).trans (by
    rw [G.span₁, Submodule.map_top, LinearEquiv.range])

/-- The images of generators on the first chart generate. -/
theorem span_image₀ {s : Set L.M₀} (hs : Submodule.span (R ⊗[k] C.A₀) s = ⊤) :
    Submodule.span (R' ⊗[k] C.A₀) (G.map₀ '' s) = ⊤ := by
  refine top_unique (G.span₀.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span (R ⊗[k] C.A₀) s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [G.map_smul₀]; exact Submodule.smul_mem _ _ hx

/-- The images of generators on the second chart generate. -/
theorem span_image₁ {s : Set L.M₁} (hs : Submodule.span (R ⊗[k] C.A₁) s = ⊤) :
    Submodule.span (R' ⊗[k] C.A₁) (G.map₁ '' s) = ⊤ := by
  refine top_unique (G.span₁.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span (R ⊗[k] C.A₁) s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [G.map_smul₁]; exact Submodule.smul_mem _ _ hx

/-- **A map factors through another over an injective map of parameters** when it sends
generators into its range and their preimages generate. -/
theorem exists_factor {S : Type u} [CommRing S] [Algebra k S] {j : S →ₐ[k] R'}
    (hj : Function.Injective j) {τ : R →ₐ[k] S} (hτ : j.comp τ = σ) {Ld : C.Bundle S}
    (χ : SemilinearMap j Ld L') {s₀ : Set L.M₀} {s₁ : Set L.M₁}
    (hs₀ : Submodule.span (R ⊗[k] C.A₀) s₀ = ⊤) (hs₁ : Submodule.span (R ⊗[k] C.A₁) s₁ = ⊤)
    (hr₀ : ∀ x ∈ s₀, G.map₀ x ∈ Set.range χ.map₀) (hr₁ : ∀ x ∈ s₁, G.map₁ x ∈ Set.range χ.map₁)
    (hp₀ : Submodule.span (S ⊗[k] C.A₀) (χ.map₀ ⁻¹' (G.map₀ '' s₀)) = ⊤)
    (hp₁ : Submodule.span (S ⊗[k] C.A₁) (χ.map₁ ⁻¹' (G.map₁ '' s₁)) = ⊤) :
    ∃ Ψ : SemilinearMap τ L Ld, ∀ x, χ.map (Ψ.map x) = G.map x := by
  obtain ⟨i₀, i₁, i⟩ := χ.injective hj
  have hcomp : ∀ (A : Type u) [CommRing A] [Algebra k A] (a : R ⊗[k] A),
      (paramMap j A).toRingHom ((paramMap τ A).toRingHom a) = (paramMap σ A).toRingHom a :=
    fun A _ _ a => (BunG.TwoChartTorsor.map_map_id (fun x => DFunLike.congr_fun hτ x) a).symm
  obtain ⟨h₀, e₀, l₀, p₀⟩ := exists_semilinear_factor (hcomp C.A₀) G.map₀ G.map_smul₀ χ.map₀
    χ.map_smul₀ i₀ hs₀ hr₀
  obtain ⟨h₁, e₁, l₁, p₁⟩ := exists_semilinear_factor (hcomp C.A₁) G.map₁ G.map_smul₁ χ.map₁
    χ.map_smul₁ i₁ hs₁ hr₁
  obtain ⟨h, e, l, -⟩ := exists_semilinear_factor (hcomp C.A) G.map G.map_smul χ.map χ.map_smul i
    (L.span_image_ι₀ hs₀) fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨Ld.ι₀ (h₀ p), by rw [χ.map_ι₀, e₀, G.map_ι₀]⟩
  exact ⟨{
    map₀ := h₀
    map₁ := h₁
    map := h
    map_smul₀ := l₀
    map_smul₁ := l₁
    map_smul := l
    map_ι₀ := fun p => i (by rw [e, χ.map_ι₀, e₀, G.map_ι₀])
    map_ι₁ := fun p => i (by rw [e, χ.map_ι₁, e₁, G.map_ι₁])
    span₀ := p₀ hp₀
    span₁ := p₁ hp₁ }, e⟩

end SemilinearMap

/-- The linear combinations on the overlap of families on the two charts. -/
abbrev overlapCombination (L : C.Bundle R) {n₀ n₁ : ℕ} (x₀ : Fin n₀ → L.M₀) (x₁ : Fin n₁ → L.M₁) :
    (Fin n₀ ⊕ Fin n₁ → R ⊗[k] C.A) →ₗ[R ⊗[k] C.A] L.M :=
  Fintype.linearCombination (R ⊗[k] C.A) (Sum.elim (fun i => L.ι₀ (x₀ i)) fun i => L.ι₁ (x₁ i))

/-- **Bundles with generators on the charts having the same relations on the overlap are
isomorphic.** -/
theorem exists_semilinearMap_of_ker_eq {L L' : C.Bundle R} {n₀ n₁ : ℕ} {x₀ : Fin n₀ → L.M₀}
    {x₁ : Fin n₁ → L.M₁} {y₀ : Fin n₀ → L'.M₀} {y₁ : Fin n₁ → L'.M₁}
    (hx₀ : Submodule.span (R ⊗[k] C.A₀) (Set.range x₀) = ⊤)
    (hx₁ : Submodule.span (R ⊗[k] C.A₁) (Set.range x₁) = ⊤)
    (hy₀ : Submodule.span (R ⊗[k] C.A₀) (Set.range y₀) = ⊤)
    (hy₁ : Submodule.span (R ⊗[k] C.A₁) (Set.range y₁) = ⊤)
    (hker : LinearMap.ker (L.overlapCombination x₀ x₁) =
      LinearMap.ker (L'.overlapCombination y₀ y₁)) :
    Nonempty (SemilinearMap (AlgHom.id k R) L L') := by
  have hsurj : ∀ {M : C.Bundle R} {z₀ : Fin n₀ → M.M₀} (z₁ : Fin n₁ → M.M₁),
      Submodule.span (R ⊗[k] C.A₀) (Set.range z₀) = ⊤ →
      Function.Surjective (M.overlapCombination z₀ z₁) := fun {M z₀} z₁ hz => by
    refine LinearMap.range_eq_top.1 ((Fintype.range_linearCombination _ _).trans ?_)
    refine top_unique (M.span_image_ι₀ hz ▸ Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  let e : L.M ≃ₗ[R ⊗[k] C.A] L'.M :=
    ((L.overlapCombination x₀ x₁).quotKerEquivOfSurjective (hsurj x₁ hx₀)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
        (L'.overlapCombination y₀ y₁).quotKerEquivOfSurjective (hsurj y₁ hy₀)
  have he : ∀ c, e (L.overlapCombination x₀ x₁ c) = L'.overlapCombination y₀ y₁ c := fun c => by
    have hc : ((L.overlapCombination x₀ x₁).quotKerEquivOfSurjective (hsurj x₁ hx₀)).symm
        (L.overlapCombination x₀ x₁ c) = Submodule.Quotient.mk c :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [e, LinearEquiv.trans_apply, hc, Submodule.quotEquivOfEq_mk]
    rfl
  have he₀ : ∀ i, e (L.ι₀ (x₀ i)) = L'.ι₀ (y₀ i) := fun i => by
    simpa [overlapCombination] using he (Pi.single (Sum.inl i) 1)
  have he₁ : ∀ i, e (L.ι₁ (x₁ i)) = L'.ι₁ (y₁ i) := fun i => by
    simpa [overlapCombination] using he (Pi.single (Sum.inr i) 1)
  have hid : ∀ (A : Type u) [CommRing A] [Algebra k A] (a : R ⊗[k] A),
      paramMap (AlgHom.id k R) A a = a := fun A _ _ a => by simp [paramMap]
  obtain ⟨h₀, g₀, l₀, p₀⟩ := exists_semilinear_factor
    (σ := (C.res₀ R).toRingHom) (τ := RingHom.id _) (j := (C.res₀ R).toRingHom) (fun _ => rfl)
    (e.toLinearMap.toAddMonoidHom.comp L.ι₀.toAddMonoidHom)
    (fun a p => (congrArg e (L.map_smul₀ a p)).trans (map_smul e _ _))
    L'.ι₀.toAddMonoidHom L'.map_smul₀ L'.injective₀ hx₀
    (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact ⟨y₀ i, (he₀ i).symm⟩)
  obtain ⟨h₁, g₁, l₁, p₁⟩ := exists_semilinear_factor
    (σ := (C.res₁ R).toRingHom) (τ := RingHom.id _) (j := (C.res₁ R).toRingHom) (fun _ => rfl)
    (e.toLinearMap.toAddMonoidHom.comp L.ι₁.toAddMonoidHom)
    (fun a p => (congrArg e (L.map_smul₁ a p)).trans (map_smul e _ _))
    L'.ι₁.toAddMonoidHom L'.map_smul₁ L'.injective₁ hx₁
    (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact ⟨y₁ i, (he₁ i).symm⟩)
  exact ⟨{
    map₀ := h₀
    map₁ := h₁
    map := e.toLinearMap.toAddMonoidHom
    map_smul₀ := fun a p => by rw [l₀, hid]; rfl
    map_smul₁ := fun a p => by rw [l₁, hid]; rfl
    map_smul := fun a p => by rw [hid]; exact map_smul e a p
    map_ι₀ := fun p => (g₀ p).symm
    map_ι₁ := fun p => (g₁ p).symm
    span₀ := p₀ (top_unique (hy₀ ▸ Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨x₀ i, ⟨i, rfl⟩, he₀ i⟩)))
    span₁ := p₁ (top_unique (hy₁ ▸ Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨x₁ i, ⟨i, rfl⟩, he₁ i⟩))) }⟩

end Bundle

end TwoChartCurve

end SatakeTheory.RankOne.ClassicalLanglands.Picard
