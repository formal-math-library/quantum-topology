/-
Sewing determines the glueing isomorphisms up to a scalar for each label.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Uniqueness
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Independence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Adapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation

/-!
# Sewing determines the glueing isomorphisms

The sewing elements of the modules of a label and its dual are unique up to a scalar, and with given
elements the glueing isomorphisms which are sewing are unique. So the glueing isomorphisms of two
modular functors, read on sections, are both sewing exactly when they agree up to one scalar for
each label.

## Main results

* `FarTopology.ConformalBlocks.IsSewing.iff_exists_smul`: **uniqueness of the glueing**.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT Filter

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} {m : ℕ}
  {V V' : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
  {e' : SectionIdentification V'} {G : S.Glueing p q g S'} {γ γ' : SewingFamily hN K}

/-- **Sewing determines the glueing isomorphisms up to a scalar for each label**: when those of `V`
are sewing, those of `V'` are so exactly when they are the same on sections, up to these scalars. -/
theorem IsSewing.iff_exists_smul (H : IsSewing V e) :
    IsSewing V' e' ↔ ∃ r : LevelLabel hN K → ℂˣ,
      ∀ {S S' : MarkedSurface} {p q : S.points}
        {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
          Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
        (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K)
        (x : V.obj (MarkedSurface.Labeled.mk S' l)) (x' : V'.obj (MarkedSurface.Labeled.mk S' l)),
        e' _ x' = e _ x → ∀ μ, e' _ (V'.glueIso G l x' μ) = r μ • e _ (V.glueIso G l x μ) := by
  obtain ⟨γ, hγ, H⟩ := H
  constructor
  · rintro ⟨γ', hγ', H'⟩
    choose r hr hrγ using fun a => (hγ' a).exists_eq_smul (hγ a)
    refine ⟨fun a => Units.mk0 (r a) (hr a), fun {S S' p q g} G l x x' hx => ?_⟩
    obtain ⟨m, c, hc, hp⟩ := PointedCurve.exists_isAdapted G
    have := Fintype.ofFinite (LevelLabel hN K)
    obtain ⟨y, hy⟩ : ∃ y, ∀ μ, e' _ (V'.glueIso G l y μ) =
        Units.mk0 (r μ) (hr μ) • e _ (V.glueIso G l x μ) :=
      ⟨(V'.glueIso G l).symm (DFinsupp.equivFunOnFintype.symm fun μ =>
        (e' _).symm (Units.mk0 (r μ) (hr μ) • e _ (V.glueIso G l x μ))), fun μ => by
          rw [LinearEquiv.apply_symm_apply]
          exact (e' _).apply_symm_apply _⟩
    obtain ⟨f, hf, h⟩ := H S S' p q g G m c hc
    obtain ⟨f', hf', h'⟩ := H' S S' p q g G m c hc
    have h1 : IsSewnNear G γ c (fun _ : Unit => l) (fun _ => (e _ x).1)
        fun _ μ => (e _ (V.glueIso G l x μ)).1 := ⟨f, hf, h.mono fun t ht _ => ht ⟨l, x⟩⟩
    have hγr : (fun μ d => r μ • γ' μ d) = γ := funext fun μ => funext fun d => (hrγ μ d).symm
    have hyr : (fun μ => (r μ)⁻¹ • (e' _ (V'.glueIso G l y μ)).1) =
        fun μ => (e _ (V.glueIso G l x μ)).1 :=
      funext fun μ => (inv_smul_eq_iff₀ (hr μ)).2 (congrArg Subtype.val (hy μ))
    have h2 : IsSewnNear G γ c (fun _ : Unit => l) (fun _ => (e' _ y).1)
        fun _ μ => (e _ (V.glueIso G l x μ)).1 := ⟨f', hf', h'.mono fun t ht _ => by
      have h2 := (ht ⟨l, y⟩).rescale fun μ => (Units.mk0 (r μ) (hr μ))⁻¹
      simp only [inv_inv, Units.val_mk0, Units.val_inv_eq_inv_val, hγr] at h2
      exact (congrArg (IsSewnAt G γ f' t l c (e' _ y).1) hyr).mp h2⟩
    have h3 := h1.eq_of_injective (Φ := fun _ => e _ x) (Φ' := fun _ => e' _ y)
      (PointedCurve.eventually_exists_isPlumbed G c hc hp)
      (fun _ c' Φ hΦ =>
        (bijective_vacuumValue hN _ c').1 ((Subtype.ext hΦ).trans (map_zero _).symm)) h2
    obtain rfl : y = x' := (e' _).injective ((congrFun h3 ()).symm.trans hx.symm)
    exact hy
  · rintro ⟨r, hr⟩
    refine ⟨_, fun a => (hγ a).smul (r a)⁻¹.ne_zero, fun S S' p q g G m c hc => ?_⟩
    obtain ⟨f, hf, h⟩ := H S S' p q g G m c hc
    refine ⟨f, hf, h.mono ?_⟩
    rintro t ht ⟨l, x'⟩
    obtain ⟨x, hx⟩ := (e _).surjective (e' _ x')
    have h1 : IsSewnAt G γ f t l c (e' _ x').1 fun μ => (e _ (V.glueIso G l x μ)).1 :=
      hx ▸ ht ⟨l, x⟩
    have h2 : (fun μ => (e' _ (V'.glueIso G l x' μ)).1) =
        fun μ => (r μ : ℂ) • (e _ (V.glueIso G l x μ)).1 :=
      funext fun μ => congrArg Subtype.val (hr G l x x' hx.symm μ)
    exact (congrArg (IsSewnAt G _ f t l c (e' _ x').1) h2).mpr (h1.rescale r)

end FarTopology.ConformalBlocks

end
