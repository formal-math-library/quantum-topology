import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.DiscreteMaps

/-!
# Transformations of sections with discrete mapping spaces

Let `A` be a family over the nerve of a category.  Natural transformations over the identity between
the functors that two sections of `A` give on homotopy categories are transformations of the
sections, if the mapping spaces between the values of the sections are discrete.

## Main results

* `SatakeTheory.MapsExtending.exists_edge_of_natTrans`
* `SatakeTheory.MapsExtending.exists_edge_of_natIso`: the invertible ones.
-/

universe v w

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MapsExtending

variable {O : Type w} [Category.{v} O] {B A : SSet.{max w v}} {t : B ⟶ nerve O} [Mono t]
  {q : A ⟶ nerve O} {j : B ⟶ A} [Quasicategory A] [InnerFibration q] {Q : Set (A _⦋0⦌)}
  (hfill : ∀ x ∈ Q, ∀ y ∈ Q, ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{max w v}) ⟶ A.mapSpace x y),
    ∃ σ : Δ[n + 2] ⟶ A.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β)

include hfill

/-- **Natural transformations of sections on homotopy categories are transformations**, if the
values have discrete mapping spaces. -/
theorem exists_edge_of_natTrans {Φ Ψ : nerve O ⟶ A} {hΦ : Φ ≫ q = 𝟙 _} {hΦj : t ≫ Φ = j}
    {hΨ : Ψ ≫ q = 𝟙 _} {hΨj : t ≫ Ψ = j} (hΦQ : ∀ x, Φ.app _ x ∈ Q) (hΨQ : ∀ x, Ψ.app _ x ∈ Q)
    (β : nerveHoFunctor Φ ⟶ nerveHoFunctor Ψ)
    (hβ : ∀ X, (indexFunctor q).IsHomLift (𝟙 X) (β.app X))
    (hβj : ∀ X, nerveEquiv.symm X ∈ Set.range (t.app (op ⦋0⦌)) → ∃ h, β.app X = eqToHom h) :
    ∃ e : Edge (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj), ∀ X : O, HomotopyCategory.homMk (((e.map
      (valueAt t _ q j (nerveEquiv.symm X))).ofEq (valueAt_vertex hΦ hΦj _)
        (valueAt_vertex hΨ hΨj _)).toTruncated) = β.app X := by
  have hid : ∀ {x y z : A _⦋0⦌} (hx : z = x) (hy : z = y) (h : HomotopyCategory.mk
      (V := (truncation 2).obj A) x = HomotopyCategory.mk y), Arrow.mk (HomotopyCategory.homMk
        ((Edge.id z).ofEq hx hy).toTruncated) = Arrow.mk (eqToHom h) := by
    rintro x _ _ rfl rfl h
    exact congrArg Arrow.mk (HomotopyCategory.homMk_id _)
  have key : ∀ x : (nerve O) _⦋0⦌, ∃ e : Edge (Φ.app _ x) (Ψ.app _ x),
      (∀ X, nerveEquiv.symm X = x →
        Arrow.mk (HomotopyCategory.homMk e.toTruncated) = Arrow.mk (β.app X)) ∧
        ∀ b, t.app _ b = x → e.edge = A.σ 0 (j.app _ b) := fun x => by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    by_cases hX : nerveEquiv.symm X ∈ Set.range (t.app (op ⦋0⦌))
    · obtain ⟨h, hh⟩ := hβj X hX
      obtain ⟨b, hb⟩ := hX
      have hj : ∀ b', t.app (op ⦋0⦌) b' = nerveEquiv.symm X →
          j.app _ b' = Φ.app (op ⦋0⦌) (nerveEquiv.symm X) ∧
            j.app _ b' = Ψ.app (op ⦋0⦌) (nerveEquiv.symm X) := fun b' h => h ▸
        ⟨congrArg (fun f : B ⟶ A => f.app _ b') hΦj.symm,
          congrArg (fun f : B ⟶ A => f.app _ b') hΨj.symm⟩
      refine ⟨(Edge.id (j.app _ b)).ofEq (hj b hb).1 (hj b hb).2, fun Y hY => ?_, fun b' hb' => ?_⟩
      · obtain rfl := nerveEquiv.symm.injective hY
        rw [hh]
        exact hid _ _ _
      · exact congrArg (A.σ 0) ((hj b hb).1.trans (hj b' hb').1.symm)
    · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (β.app X)
      refine ⟨e, fun Y h => ?_, fun b hb => absurd ⟨b, hb⟩ hX⟩
      obtain rfl := nerveEquiv.symm.injective h
      exact congrArg Arrow.mk he
  choose e he hej using key
  have he' : ∀ X, HomotopyCategory.homMk (e (nerveEquiv.symm X)).toTruncated = β.app X := fun X =>
    Arrow.mk_injective _ _ (he _ X rfl)
  have hmk : ∀ {a b : ((truncation 2).obj A).HomotopyCategory} {X : O} (φ : a ⟶ b),
      (indexFunctor q).IsHomLift (𝟙 X) φ →
        ComposableArrows.mk₁ ((indexFunctor q).map φ) = ComposableArrows.mk₁ (𝟙 X) := by
    intro a b X φ hφ
    have h₀ := IsHomLift.domain_eq (indexFunctor q) (𝟙 X) φ
    have h₁ := IsHomLift.codomain_eq (indexFunctor q) (𝟙 X) φ
    have h := IsHomLift.fac' (indexFunctor q) (𝟙 X) φ
    exact ComposableArrows.ext₁ h₀ h₁ h
  have hvert : ∀ x, q.app _ (e x).edge = (nerve O).σ 0 x := fun x => by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    exact ((mk₁_arrowBelow q (e _)).symm.trans (congrArg ComposableArrows.mk₁ ((indexFunctor_map q
      (e _)).symm.trans (congrArg _ (he' X))))).trans ((hmk _ (hβ X)).trans
        (nerve.σ₀_mk₀_eq X).symm)
  have hnat : ∀ {x y : (nerve O) _⦋0⦌} (a : Edge x y), HomotopyCategory.homMk (e x).toTruncated ≫
      HomotopyCategory.homMk (a.map Ψ).toTruncated = HomotopyCategory.homMk (a.map Φ).toTruncated ≫
        HomotopyCategory.homMk (e y).toTruncated := fun {x y} a => by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ : ∃ f : X ⟶ Y, nerve.edgeMk f = a := ⟨nerve.homEquiv a, by
      exact nerve.homEquiv.symm_apply_apply a⟩
    exact (congrArg (· ≫ _) (he' X)).trans ((β.naturality f).symm.trans
      (congrArg (_ ≫ ·) (he' Y).symm))
  obtain ⟨e', h⟩ := exists_edge_of_natural hfill (hΦ := hΦ) (hΦj := hΦj) (hΨ := hΨ) (hΨj := hΨj)
    hΦQ hΨQ e hvert (fun b => hej _ b rfl) hnat
  exact ⟨e', fun X => (h _).trans (he' X)⟩

/-- Natural isomorphisms are equivalences, under the same hypotheses. -/
theorem exists_edge_of_natIso {Φ Ψ : nerve O ⟶ A} {hΦ : Φ ≫ q = 𝟙 _} {hΦj : t ≫ Φ = j}
    {hΨ : Ψ ≫ q = 𝟙 _} {hΨj : t ≫ Ψ = j} (hΦQ : ∀ x, Φ.app _ x ∈ Q) (hΨQ : ∀ x, Ψ.app _ x ∈ Q)
    (β : nerveHoFunctor Φ ≅ nerveHoFunctor Ψ)
    (hβ : ∀ X, (indexFunctor q).IsHomLift (𝟙 X) (β.hom.app X))
    (hβj : ∀ X, nerveEquiv.symm X ∈ Set.range (t.app (op ⦋0⦌)) → ∃ h, β.hom.app X = eqToHom h) :
    ∃ e : Edge (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj),
      (MapsExtending t (𝟙 _) q j).IsInvertibleEdge e.edge ∧
        ∀ X : O, HomotopyCategory.homMk (((e.map (valueAt t _ q j (nerveEquiv.symm X))).ofEq
          (valueAt_vertex hΦ hΦj _) (valueAt_vertex hΨ hΨj _)).toTruncated) = β.hom.app X := by
  obtain ⟨e, he⟩ := exists_edge_of_natTrans hfill (hΦ := hΦ) (hΦj := hΦj) (hΨ := hΨ) (hΨj := hΨj)
    hΦQ hΨQ β.hom hβ hβj
  obtain ⟨e', he'⟩ := exists_edge_of_natTrans hfill (hΦ := hΨ) (hΦj := hΨj) (hΨ := hΦ)
    (hΨj := hΦj) hΨQ hΦQ β.inv (fun X => by
      have : (indexFunctor q).IsHomLift (𝟙 X) (Iso.app β X).hom := hβ X
      exact IsHomLift.lift_id_inv (indexFunctor q) X (Iso.app β X)) fun X hX => by
        obtain ⟨h, hh⟩ := hβj X hX
        refine ⟨h.symm, ?_⟩
        have := β.hom_inv_id_app X
        rw [hh] at this
        rw [← cancel_epi (eqToHom h), this, eqToHom_trans, eqToHom_refl]
  have key : ∀ {Φ Ψ : nerve O ⟶ A} {hΦ : Φ ≫ q = 𝟙 _} {hΦj : t ≫ Φ = j} {hΨ : Ψ ≫ q = 𝟙 _}
      {hΨj : t ≫ Ψ = j} (hΦQ : ∀ x, Φ.app _ x ∈ Q) (hΨQ : ∀ x, Ψ.app _ x ∈ Q)
      (e : Edge (vertex Φ hΦ hΦj) (vertex Ψ hΨ hΨj))
      (e' : Edge (vertex Ψ hΨ hΨj) (vertex Φ hΦ hΦj)),
      (∀ v, HomotopyCategory.homMk (((e.map (valueAt t _ q j v)).ofEq
        (valueAt_vertex hΦ hΦj _) (valueAt_vertex hΨ hΨj _)).toTruncated) ≫
          HomotopyCategory.homMk (((e'.map (valueAt t _ q j v)).ofEq
            (valueAt_vertex hΨ hΨj _) (valueAt_vertex hΦ hΦj _)).toTruncated) = 𝟙 _) →
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated = 𝟙 _ := by
    intro Φ Ψ hΦ hΦj hΨ hΨj hΦQ hΨQ e e' h
    have hid : ∀ {Z : SSet.{max w v}} (z : Z _⦋0⦌),
        HomotopyCategory.homMk (Edge.id z).toTruncated ≫
          HomotopyCategory.homMk (Edge.id z).toTruncated = 𝟙 _ := fun z =>
      (congrArg₂ (· ≫ ·) (HomotopyCategory.homMk_id _) (HomotopyCategory.homMk_id _)).trans
        (Category.id_comp _)
    have hQ : ∀ {Ξ : nerve O ⟶ A} (hΞ : Ξ ≫ q = 𝟙 _) (hΞj : t ≫ Ξ = j), (∀ x, Ξ.app _ x ∈ Q) →
        ∀ v, (valueAt t _ q j v).app _ (vertex Ξ hΞ hΞj) ∈ Q := fun hΞ hΞj h v =>
      Set.mem_of_eq_of_mem (valueAt_vertex hΞ hΞj v) (h v)
    refine ((isSquare_iff e e' (Edge.id _) (Edge.id _)).1 (isSquare_of_valueAt hfill (hQ _ _ hΦQ)
      (hQ _ _ hΨQ) (hQ _ _ hΦQ) (hQ _ _ hΦQ) e e' (Edge.id _) (Edge.id _) fun v => ?_)).trans
        (hid _)
    have hv : (valueAt t _ q j v).app _ (Edge.id (vertex Φ hΦ hΦj)).edge =
        (Edge.id (Φ.app _ v)).edge :=
      (SSet.σ_naturality_apply _ 0 _).trans (congrArg (A.σ 0) (valueAt_vertex hΦ hΦj v))
    rw [hv]
    exact (isSquare_iff ((e.map (valueAt t _ q j v)).ofEq (valueAt_vertex hΦ hΦj _)
      (valueAt_vertex hΨ hΨj _)) ((e'.map (valueAt t _ q j v)).ofEq (valueAt_vertex hΨ hΨj _)
        (valueAt_vertex hΦ hΦj _)) (Edge.id _) (Edge.id _)).2 ((h v).trans (hid _).symm)
  refine ⟨e, (isInvertibleEdge_iff_isIso_homMk e).2 ⟨HomotopyCategory.homMk e'.toTruncated,
    key hΦQ hΨQ e e' fun v => ?_, key hΨQ hΦQ e' e fun v => ?_⟩, he⟩
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
    rw [he, he']
    exact β.hom_inv_id_app X
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
    rw [he, he']
    exact β.inv_hom_id_app X

end SatakeTheory.MapsExtending

end
