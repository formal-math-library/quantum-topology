import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.IrreducibleGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual

/-!
# The component of the graphs of loops

For a self-dual realisation the graphs of the loops of one level have in each representation one
dimension, so they lie in a product of opens of Grassmannians, one from each factor of the graph
ambient. This part is open, closed and irreducible.

## Main results

* `SatakeTheory.IsSelfDual.finrank_graphWindow`: the dimension of the graphs.
* `SatakeTheory.IsSelfDual.exists_graphComponent`: the graphs lie in one component.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsSatake LanglandsStatement

namespace SatakeTheory

/-- The dimension of the preimage of a subspace under a map onto. -/
theorem finrank_add_finrank_comap {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] {f : V →ₗ[k] W}
    (hf : Function.Surjective f) (U : Submodule k W) :
    Module.finrank k V + Module.finrank k U =
      Module.finrank k W + Module.finrank k (U.comap f) := by
  have hs : Function.Surjective (U.mkQ.comp f) := by
    rw [LinearMap.coe_comp]
    exact U.mkQ_surjective.comp hf
  have h := LinearMap.finrank_range_add_finrank_ker (U.mkQ.comp f)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, LinearMap.ker_comp, U.ker_mkQ] at h
  have h' := U.finrank_quotient_add_finrank
  omega

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- **The graphs of loops have one dimension.** -/
theorem IsSelfDual.finrank_graphWindow (hρ : IsSelfDual ρ) {N : ℕ} {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) (a : ℕ) (j : Fin ρ.count) :
    Module.finrank k (graphWindow ρ a (a + N) g j) = (a + (a + N)) * ρ.size j := by
  let Γ := graphWindow ρ a (a + N) g j
  let l : Γ →ₗ[k] (ρ.Slots j a → k) := (LinearMap.funLeft k k Sum.inl).comp Γ.subtype
  let r : Γ →ₗ[k] (ρ.Slots j (a + N) → k) := (LinearMap.funLeft k k Sum.inr).comp Γ.subtype
  have hl : Function.Surjective l := fun f => by
    obtain ⟨v, hv, h⟩ := exists_mem_graphWindow ρ (a + N) j f
    exact ⟨⟨v, hv⟩, h⟩
  have hr : Function.Injective r := (injective_iff_map_eq_zero r).2 fun v hv =>
    Subtype.ext (eq_zero_of_mem_graphWindow ρ hg j v.2 hv)
  let U := ρ.window a (1 : LoopGroup k H k) j
  have hU : (U.comap l).map r = ρ.window (a + N) g j := by
    ext w
    rw [← exists_graphWindow_window_one_iff ρ rfl hg]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨l v, hv, ?_⟩
      convert v.2
      exact Sum.elim_comp_inl_inr _
    · rintro ⟨v, hv, h⟩
      exact ⟨⟨_, h⟩, hv, rfl⟩
  have h := finrank_add_finrank_comap hl U
  rw [(Submodule.equivMapOfInjective r hr (U.comap l)).finrank_eq, hU,
    hρ.finrank_window (isBounded_one ρ a), hρ.finrank_window (isBounded_mono ρ (by omega) hg),
    Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin] at h
  have : Module.finrank k Γ = (a + (a + N)) * ρ.size j := by nlinarith
  exact this

section Part

variable (k) (ι κ : Type u) [Fintype ι] [Fintype κ] (d : Fin (Fintype.card (ι ⊕ κ) + 1))

/-- The graphs of dimension `d`. -/
def graphPart : (graphFactor k ι κ).left.Opens :=
  (graphFactorι k ι κ).left ⁻¹ᵁ (latticeFactorι k (ι ⊕ κ) d).opensRange

theorem isClosed_graphPart : IsClosed (graphPart k ι κ d : Set (graphFactor k ι κ).left) := by
  refine IsClosed.preimage (graphFactorι k ι κ).left.continuous
    (isClosed_of_cover (W := fun d => (latticeFactorι k (ι ⊕ κ) d).opensRange)
      (fun d d' hd => ?_) ?_ d)
  · refine eq_bot_iff.2 ?_
    rintro _ ⟨⟨z, rfl⟩, ⟨z', h⟩⟩
    exact hd (latticeFactorι_eq k _ h.symm)
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨d, z, h⟩ := exists_latticeFactorι k _ y
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨d, z, h⟩

variable {k ι κ d} in
theorem geometricallyIrreducible_graphPart
    (h : (graphPart k ι κ d : Set (graphFactor k ι κ).left).Nonempty) :
    GeometricallyIrreducible ((graphPart k ι κ d).ι ≫ (graphFactor k ι κ).hom) := by
  let U := graphPart k ι κ d
  have := isOpenImmersion_graphFactorι k ι κ
  have := Grassmannian.geometricallyIrreducible_toBase k (ι ⊕ κ) d
  let f := IsOpenImmersion.lift (latticeFactorι k (ι ⊕ κ) d) (U.ι ≫ (graphFactorι k ι κ).left) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)
  have hf : f ≫ latticeFactorι k (ι ⊕ κ) d = U.ι ≫ (graphFactorι k ι κ).left :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (f ≫ latticeFactorι k (ι ⊕ κ) d) := hf ▸ inferInstance
  have := IsOpenImmersion.of_comp f (latticeFactorι k (ι ⊕ κ) d)
  have e : U.ι ≫ (graphFactor k ι κ).hom = f ≫ Grassmannian.toBase k (ι ⊕ κ) d := by
    rw [← latticeFactorι_hom, reassoc_of% hf, Over.w]
  have : Surjective (f ≫ Grassmannian.toBase k (ι ⊕ κ) d) := ⟨fun y => by
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, hx⟩, Subsingleton.elim _ _⟩⟩
  rw [e]
  infer_instance

end Part

/-- **The graphs of loops lie in one component**: for a self-dual realisation the graphs of the
loops of level `b - a` lie in one irreducible open and closed part of the graph ambient. -/
theorem IsSelfDual.exists_graphComponent (hρ : IsSelfDual ρ) {a b : ℕ} (hab : a ≤ b) :
    ∃ V : (graphAmbient ρ a b).left.Opens, IsClosed (V : Set (graphAmbient ρ a b).left) ∧
      IsIrreducible (V : Set (graphAmbient ρ a b).left) ∧
        (graphLocus ρ a b : Set (graphAmbient ρ a b).left) ⊆ V := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  let d (j : Fin ρ.count) : Fin (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j (a + N)) + 1) :=
    ⟨(a + (a + N)) * ρ.size j, hρ.finrank_graphWindow (isBounded_one ρ N) a j ▸
      finrank_graphWindow_lt ρ a (a + N) 1 j⟩
  let U (j : Fin ρ.count) := graphPart k (ρ.Slots j a) (ρ.Slots j (a + N)) (d j)
  have hU {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count) :
      (Pi.π _ j : graphAmbient ρ a (a + N) ⟶ _).left
        ((graphPoint ρ a N g hg).left (IsLocalRing.closedPoint k)) ∈ U j := by
    have h := congrArg (fun f => f.left (IsLocalRing.closedPoint k))
      (graphPoint_factor (M := a) ρ g hg j)
    have hd : d j = ⟨_, finrank_graphWindow_lt ρ a (a + N) g j⟩ :=
      Fin.ext (hρ.finrank_graphWindow hg a j).symm
    show (graphFactorι k _ _).left _ ∈ (latticeFactorι k _ (d j)).opensRange
    rw [hd]
    exact ⟨_, h.symm⟩
  let V : (graphAmbient ρ a (a + N)).left.Opens :=
    ⟨⋂ j, (Pi.π _ j : graphAmbient ρ a (a + N) ⟶ _).left ⁻¹' (U j : Set _),
      isOpen_iInter_of_finite fun j => (U j).isOpen.preimage (Scheme.Hom.continuous _)⟩
  have hV : IsClosed (V : Set (graphAmbient ρ a (a + N)).left) := isClosed_iInter fun j =>
    (isClosed_graphPart k _ _ (d j)).preimage (Scheme.Hom.continuous _)
  have (j : Fin ρ.count) : GeometricallyIrreducible
      ((U j).ι ≫ (graphFactor k (ρ.Slots j a) (ρ.Slots j (a + N))).hom) :=
    geometricallyIrreducible_graphPart ⟨_, hU (isBounded_one ρ N) j⟩
  refine ⟨V, hV, isIrreducible_iInter_preimage U, ?_⟩
  rw [coe_graphLocus]
  refine closure_minimal ?_ hV
  rintro _ ⟨g, rfl⟩
  exact Set.mem_iInter.2 fun j => hU g.2 j

end SatakeTheory

end
