/-
One glueing isomorphism for all adapted curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Restriction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.ComponentPoints

/-!
# Independence of the adapted curve

Isomorphisms sewn near an extension are sewn near the curve, and near one curve they are unique.
So two adapted curves have the same isomorphisms when two curves with one and the same further
point in each component have: these are joined to the given ones through extensions by fresh
points.

## Main definitions

* `FarTopology.ConformalBlocks.IsSewingNear`: isomorphisms sewn near a curve.

## Main results

* `FarTopology.ConformalBlocks.exists_isSewingNear_forall`.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT Filter Function Set

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m m' : ℕ}

/-- Every component holds a further point. -/
abbrev HasFurtherPoints (c : PointedCurve S m) : Prop :=
  ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x

/-- The isomorphisms `E` are **sewing near `c`**: one factor serves all labels and sections. -/
abbrev IsSewingNear (G : S.Glueing p q g S') (γ : SewingFamily hN K) (c : PointedCurve S m)
    (E : ∀ l : S'.points → LevelLabel hN K, sectionSpace (MarkedSurface.Labeled.mk S' l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ))) : Prop :=
  IsSewnNear G γ c (fun i : Σ l, sectionSpace (MarkedSurface.Labeled.mk S' l) => i.1)
    (fun i => i.2.1) fun i μ => (E i.1 i.2 μ).1

/-- An extension is adapted exactly when the curve is. -/
theorem IsExtension.isAdapted_iff {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
    {d : PointedCurve S m'} (h : IsExtension j c d) : d.IsAdapted g ↔ c.IsAdapted g := by
  have hdiff : ∀ x : S.points, coordinateDifferential (d.coord (Sum.inl x)) x =
      coordinateDifferential (c.coord (Sum.inl x)) x := fun x => by
    have h' := (h.2 (Sum.inl x)).2
    rw [show c.point (Sum.inl x) = x from c.point_inl x] at h'
    unfold coordinateDifferential
    rw [← h'.mfderiv_eq]
    rfl
  unfold PointedCurve.IsAdapted
  rw [hdiff, hdiff]

variable {G : S.Glueing p q g S'} {γ : SewingFamily hN K}

/-- The family sewn from given sections through isomorphisms sewing near `c`. -/
theorem IsSewingNear.symm_isSewnNear {c : PointedCurve S m} {E} (h : IsSewingNear G γ c E) :
    IsSewnNear G γ c
      (fun i : Σ l : S'.points → LevelLabel hN K,
        ∀ μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ)) => i.1)
      (fun i => ((E i.1).symm i.2).1) fun i μ => (i.2 μ).1 := by
  obtain ⟨f, hf, hev⟩ := h
  refine ⟨f, hf, ?_⟩
  apply Filter.Eventually.mono hev
  intro t ht i
  obtain ⟨l, P⟩ := i
  have h' : IsSewnAt G γ f t l c ((E l).symm P).1 fun μ => (E l ((E l).symm P) μ).1 :=
    ht ⟨l, (E l).symm P⟩
  have he : (fun μ => (E l ((E l).symm P) μ).1) = fun μ => (P μ).1 :=
    funext fun μ => congrArg Subtype.val (congrFun ((E l).apply_symm_apply P) μ)
  rw [he] at h'
  exact h'

/-- **Isomorphisms sewing near one curve are unique.** -/
theorem IsSewingNear.eq {c : PointedCurve S m}
    (hpl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G c t c')
    (hinj : ∀ (l : S'.points → LevelLabel hN K) (c' : PointedCurve S' m)
      (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)), Φ.1 m c' = 0 → Φ = 0)
    {E E'} (h : IsSewingNear G γ c E) (h' : IsSewingNear G γ c E') : E = E' := by
  have key := IsSewnNear.eq_of_injective (G := G) (γ := γ)
    (l := fun i : Σ l : S'.points → LevelLabel hN K,
      ∀ μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ)) => i.1)
    (Φ := fun i => (E i.1).symm i.2) (Φ' := fun i => (E' i.1).symm i.2)
    (Ψ := fun i μ => (i.2 μ).1) hpl (fun i c' Φ => hinj i.1 c' Φ)
    h.symm_isSewnNear h'.symm_isSewnNear
  exact funext fun l => LinearEquiv.symm_bijective.injective
    (LinearEquiv.ext fun Ψ => congrFun key ⟨l, Ψ⟩)

/-- **One isomorphism for all adapted curves**: if each adapted curve with further points in all
components has sewing isomorphisms, and these are the same at two such curves with the same
points, then one family is sewing near every adapted curve. -/
theorem exists_isSewingNear_forall
    (hbase : ∃ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g ∧ HasFurtherPoints c)
    (hpl : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g → HasFurtherPoints c →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G c t c')
    (hinj : ∀ (m : ℕ) (l : S'.points → LevelLabel hN K) (c' : PointedCurve S' m)
      (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)), Φ.1 m c' = 0 → Φ = 0)
    (hsame : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      ∀ (t : ℝ) (c₁ c₂ : PointedCurve S' m), PointedCurve.IsPlumbed G c t c₁ →
        PointedCurve.IsPlumbed G c t c₂ → ∀ (l : S'.points → LevelLabel hN K)
          (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)), Φ.1 m c₁ = Φ.1 m c₂)
    (hex : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g → HasFurtherPoints c →
      ∃ E, IsSewingNear G γ c E)
    (hpath : ∀ (m : ℕ) (c c₁ : PointedCurve S m), c.IsAdapted g → c₁.IsAdapted g →
      HasFurtherPoints c → c.point = c₁.point → ∀ E, IsSewingNear G γ c E →
        IsSewingNear G γ c₁ E) :
    ∃ E, ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g → IsSewingNear G γ c E := by
  have huniq : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g → HasFurtherPoints c →
      ∀ E E', IsSewingNear G γ c E → IsSewingNear G γ c E' → E = E' :=
    fun m c hc hp E E' => IsSewingNear.eq (hpl m c hc hp) (hinj m)
  -- near an extension is near the curve
  have hdown : ∀ (m m' : ℕ) (j : Fin m ↪ Fin m') (c : PointedCurve S m) (d : PointedCurve S m'),
      IsExtension j c d → d.IsAdapted g → HasFurtherPoints d → ∀ E, IsSewingNear G γ d E →
        IsSewingNear G γ c E := fun m m' j c d hext hd hp E h =>
    IsSewnNear.of_isExtension hext hd hp (hpl m') (hsame m c (hext.isAdapted_iff.1 hd))
      (l := fun i : Σ l, sectionSpace (MarkedSurface.Labeled.mk S' l) => i.1)
      (Φ := fun i => i.2) (Ψ := fun i => E i.1 i.2) h
  -- hence near a curve is near an extension
  have hup : ∀ (m m' : ℕ) (j : Fin m ↪ Fin m') (c : PointedCurve S m) (d : PointedCurve S m'),
      IsExtension j c d → d.IsAdapted g → HasFurtherPoints c → HasFurtherPoints d → ∀ E,
        IsSewingNear G γ c E → IsSewingNear G γ d E := fun m m' j c d hext hd hp hp' E h => by
    obtain ⟨E', hE'⟩ := hex m' d hd hp'
    rwa [huniq m c (hext.isAdapted_iff.1 hd) hp E E' h (hdown m m' j c d hext hd hp' E' hE')]
  obtain ⟨m₀, c₀, hc₀, hp₀⟩ := hbase
  obtain ⟨E, hE⟩ := hex m₀ c₀ hc₀ hp₀
  suffices hmain : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g → HasFurtherPoints c →
      IsSewingNear G γ c E by
    refine ⟨E, fun m c hc => ?_⟩
    obtain ⟨n, x, hx, hmeet⟩ := exists_embedding_meeting_components S.surface (finite_range c.point)
    obtain ⟨d, -, hext, hdx⟩ := c.exists_extension x hx
    have hd : d.IsAdapted g := hext.isAdapted_iff.2 hc
    have hpd : HasFurtherPoints d := fun y => by
      obtain ⟨k, hk⟩ := hmeet y
      exact ⟨Fin.natAdd m k, hdx k ▸ hk⟩
    exact hdown _ _ _ c d hext hd hpd E (hmain _ d hd hpd)
  intro m c hc hp
  obtain ⟨n, x, hx, hmeet⟩ := exists_embedding_meeting_components S.surface
    ((finite_range c.point).union (finite_range c₀.point))
  have side : ∀ (k : ℕ) (e : PointedCurve S k), e.IsAdapted g → HasFurtherPoints e →
      range e.point ⊆ range c.point ∪ range c₀.point →
      ∃ e' : PointedCurve S n, e'.IsAdapted g ∧ HasFurtherPoints e' ∧
        e'.point = Sum.elim (fun y : S.points => (y : S.surface.carrier)) x ∧
          ∀ E, IsSewingNear G γ e E ↔ IsSewingNear G γ e' E := by
    intro k e he hpe hsub
    obtain ⟨d, -, hext, hdx⟩ := e.exists_extension x fun i h => hx i (hsub h)
    have hd : d.IsAdapted g := hext.isAdapted_iff.2 he
    have hpd : HasFurtherPoints d := fun y => by
      obtain ⟨i, hi⟩ := hmeet y
      exact ⟨Fin.natAdd k i, hdx i ▸ hi⟩
    have hmeet' : ∀ y, ∃ i : PointIndex S n, d.point (i.map id (Fin.natAddEmb k)) ∈
        connectedComponent (α := S.surface.carrier) y := fun y => by
      obtain ⟨i, hi⟩ := hmeet y
      exact ⟨Sum.inr i, (hdx i).symm ▸ hi⟩
    have hext' := d.isExtension_keepPoints (Fin.natAddEmb k) hmeet'
    have hp' : HasFurtherPoints (d.keepPoints (Fin.natAddEmb k) hmeet') := fun y => by
      obtain ⟨i, hi⟩ := hmeet y
      exact ⟨i, (hdx i).symm ▸ hi⟩
    refine ⟨_, hext'.isAdapted_iff.1 hd, hp', funext ?_, fun E => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rintro (y | i)
      · exact d.point_inl y
      · exact hdx i
    · exact hdown _ _ _ _ d hext' hd hpd E (hup _ _ _ e d hext hd hpe hpd E h)
    · exact hdown _ _ _ e d hext hd hpd E (hup _ _ _ _ d hext' hd hp' hpd E h)
  obtain ⟨e₀, he₀, hpe₀, hpt₀, hiff₀⟩ := side m₀ c₀ hc₀ hp₀ subset_union_right
  obtain ⟨e, he, -, hpt, hiff⟩ := side m c hc hp subset_union_left
  exact (hiff E).2 (hpath n e₀ e he₀ he hpe₀ (hpt₀.trans hpt.symm) E ((hiff₀ E).1 hE))

end FarTopology.ConformalBlocks

end
