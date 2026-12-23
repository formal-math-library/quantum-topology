/-
Vacua modular functors agree up to isomorphism and one scalar for each label.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Equiv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Equiv

/-!
# Uniqueness of the vacua modular functor

Two vacua modular functors have their spaces identified with the same spaces of sections.  The
images of sections and the products of sections being unique, the composite identification is
natural and multiplicative; the sewing elements being unique up to one scalar for each label and
sewing isomorphisms being unique for given elements, it carries the glueing isomorphisms of the
one, rescaled label by label, to those of the other.

## Main results

* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.exists_isomorphism_rescale`.
-/

noncomputable section

open CategoryTheory CFT BordismB BordismB.MarkedSurface Filter
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold Topology

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {V : BordismB.ModularFunctor (LevelLabel hN K)}
  {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

open scoped Classical in
/-- The glueing isomorphisms of `V` read on sections through `e`. -/
def sectionGlueing (e : SectionIdentification V) (G : S.Glueing p q g S')
    (l : S'.points → LevelLabel hN K) :
    sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (Labeled.mk S (G.label l μ)) :=
  haveI := Fintype.ofFinite (LevelLabel hN K)
  (e _).symm.trans ((V.glueIso G l).trans ((DirectSum.linearEquivFunOnFintype ℂ _ _).trans
    (LinearEquiv.piCongrRight fun _ => e _)))

/-- Its component of a label. -/
theorem sectionGlueing_apply (e : SectionIdentification V) (G : S.Glueing p q g S')
    (l : S'.points → LevelLabel hN K) (x : V.obj (Labeled.mk S' l)) (μ : LevelLabel hN K) :
    sectionGlueing e G l (e _ x) μ = e _ (V.glueIso G l x μ) := by
  simp only [sectionGlueing, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The glueing isomorphisms read on sections are sewing near each curve at which those of `V`
are. -/
theorem isSewingNear_sectionGlueing {e : SectionIdentification V} {G : S.Glueing p q g S'}
    {γ : SewingFamily hN K} {m : ℕ} {c : PointedCurve S m}
    (h : IsSewnNear G γ c (fun i : Σ l, V.obj (Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1) :
    IsSewingNear G γ c (sectionGlueing e G) := by
  obtain ⟨f, hf, hev⟩ := h
  refine ⟨f, hf, hev.mono fun t ht ⟨l, Φ⟩ => ?_⟩
  show IsSewnAt G γ f t l c Φ.1 fun μ => (sectionGlueing e G l Φ μ).1
  rw [← (e (Labeled.mk S' l)).apply_symm_apply Φ,
    funext fun μ => congrArg Subtype.val
      (sectionGlueing_apply e G l ((e (Labeled.mk S' l)).symm Φ) μ)]
  exact ht ⟨l, (e (Labeled.mk S' l)).symm Φ⟩

/-- **The vacua modular functor is unique** up to isomorphism and one scalar for each label. -/
theorem IsVacuaModularFunctor.exists_isomorphism_rescale
    {W : BordismB.ModularFunctor (LevelLabel hN K)} (hV : IsVacuaModularFunctor V)
    (hW : IsVacuaModularFunctor W) :
    ∃ a : LevelLabel hN K → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism (ConformalBlocks.rescale a V) W) := by
  obtain ⟨e, hVe⟩ := hV
  obtain ⟨e', hWe⟩ := hW
  obtain ⟨he, -, γ, hγ, hsew⟩ := id hVe
  obtain ⟨he', -, γ', hγ', hsew'⟩ := id hWe
  choose b hb0 hb using fun μ => (hγ μ).exists_eq_smul (hγ' μ)
  let a : LevelLabel hN K → ℂˣ := fun μ => (Units.mk0 (b μ) (hb0 μ))⁻¹
  let U := ConformalBlocks.rescale a V
  have hUsew : ∀ (S S' : MarkedSurface) (p q : S.points)
      (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ' c (fun i : Σ l, U.obj (Labeled.mk S' l) => i.1)
        (fun i => (e _ i.2).1) fun i μ => (e _ (U.glueIso G i.1 i.2 μ)).1 := by
    intro S S' p q g G m c hc
    obtain ⟨f, hf, hev⟩ := hsew S S' p q g G m c hc
    refine ⟨f, hf, hev.mono fun t ht i => ?_⟩
    have h' := (ht i).rescale a
    have hγ'' : (fun μ d => ((a μ)⁻¹ : ℂˣ).1 • γ μ d) = γ' :=
      funext fun μ => funext fun d => by simp [a, hb μ d]
    rw [hγ''] at h'
    show IsSewnAt G γ' f t i.1 c (e _ i.2).1 fun μ =>
      (e _ ((a μ : ℂ) • V.glueIso G i.1 i.2 μ)).1
    simp only [map_smul, Submodule.coe_smul]
    exact h'
  refine ⟨a, ⟨?_⟩⟩
  let I : ∀ X, U.obj X ≃ₗ[ℂ] W.obj X := fun X => (e X).trans (e' X).symm
  have hI : ∀ X (x : U.obj X), e' X (I X x) = e X x := fun X x => (e' X).apply_symm_apply _
  have hmap : ∀ (X Y : Labeled (LevelLabel hN K)) (f : X ⟶ Y) (x : U.obj X),
      I Y (U.map f x) = W.map f (I X x) := fun X Y f x => by
    refine (e' Y).injective ((hI _ _).trans ?_)
    have h₁ := he X Y f x
    have h₂ := he' X Y f (I X x)
    rw [hI] at h₂
    exact (existsUnique_isSectionImage f (e X x)).unique h₁ h₂
  have hglue : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (l : S'.points → LevelLabel hN K) (x : U.obj (Labeled.mk S' l))
      (μ : LevelLabel hN K),
      W.glueIso G l (I _ x) μ = I _ (U.glueIso G l x μ) := by
    intro S S' p q g G l x μ
    obtain ⟨m, c, hc, hp⟩ := PointedCurve.exists_isAdapted G
    have h := IsSewingNear.eq (PointedCurve.eventually_exists_isPlumbed G c hc hp)
      (fun _ d _ h0 => section_eq_of_apply_eq (c := d) (Φ' := 0) h0)
      (isSewingNear_sectionGlueing (V := U) (hUsew S S' p q g G m c hc))
      (isSewingNear_sectionGlueing (hsew' S S' p q g G m c hc))
    refine (e' _).injective (Eq.trans ?_ (hI _ _).symm)
    have h₁ := congrFun (LinearEquiv.congr_fun (congrFun h l) (e _ x)) μ
    replace h₁ := (sectionGlueing_apply (V := U) e G l x μ).symm.trans h₁
    have h₂ := sectionGlueing_apply e' G l (I _ x) μ
    rw [hI] at h₂
    exact h₂.symm.trans h₁.symm
  refine
    { natIso := NatIso.ofComponents (fun X => (I X).toFGModuleCatIso) fun {X Y} f => ?_
      unionIso_app := fun X Y x => ?_
      glueIso_app := fun G l x μ => hglue G l x μ }
  · ext x
    exact hmap X Y f x
  · let y := (W.unionIso X Y).symm
      (TensorProduct.map (I X).toLinearMap (I Y).toLinearMap (U.unionIso X Y x))
    have hy : I (X.sum Y) x = y := by
      refine (e' _).injective ((hI _ _).trans ?_)
      have ht : TensorProduct.map (e' X).toLinearMap (e' Y).toLinearMap (W.unionIso X Y y) =
          TensorProduct.map (e X).toLinearMap (e Y).toLinearMap (U.unionIso X Y x) := by
        simp only [y, LinearEquiv.apply_symm_apply]
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
        exact congrArg₂ (fun F G => TensorProduct.map F G (U.unionIso X Y x))
          (LinearMap.ext fun z => hI X z) (LinearMap.ext fun z => hI Y z)
      exact (hVe.labeledProduct_map x).symm.trans
        ((congrArg _ ht.symm).trans (hWe.labeledProduct_map y))
    exact (congrArg (W.unionIso X Y) hy).trans ((W.unionIso X Y).apply_symm_apply _)

end FarTopology.ConformalBlocks

end
