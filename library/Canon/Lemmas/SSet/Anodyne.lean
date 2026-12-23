import Canon.Lemmas.SSet.KanHomotopy

/-!
# Anodyne extensions are weak equivalences

Restriction along an anodyne extension `i : A ⟶ B`, between the function complexes into a Kan
complex `W`, lifts against every monomorphism (the pushout-product of `i` with a monomorphism is
anodyne). Lifting against the inclusion of the two vertices of `Δ[1]` turns a homotopy between the
restrictions of two maps `B ⟶ W` into a homotopy between the maps. Hence `i` is a weak
equivalence: a bijection on homotopy classes of maps into every Kan complex. In particular the
horn inclusions are weak equivalences, so that a constant simplicial presheaf which is
injectively fibrant is constant at a Kan complex; the horn `Λ[2, 1]` is not one.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u v w

namespace SSet.KanHomotopy

open SSet CartesianMonoidalCategory MonoidalClosed HomotopicalAlgebra

/-- Restriction along an anodyne extension, between the function complexes into a Kan complex,
lifts against every monomorphism. -/
theorem rlp_monomorphisms_pre {A B : SSet.{u}} (i : A ⟶ B) (hi : anodyneExtensions i)
    (W : SSet.{u}) [KanComplex W] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app W) := by
  intro K L j hj
  have : Mono j := hj
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i
    (terminal.from W) terminalIsTerminal
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  change HasLiftingProperty j sq₁₃.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃]
  exact anodyneExtensions_pushoutObjObjι' sq₁₂ hi _ (by
    rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)

/-- The map from the discrete simplicial set on `T` with prescribed vertices. -/
def vertexMap {T : Type u} (E : SSet.{u}) (e : T → E _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).obj T ⟶ E where
  app n := ↾fun t => E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (e t)
  naturality n m θ := by
    ext t
    change E.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (e t) =
      E.map θ (E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (e t))
    rw [← Functor.map_comp_apply]
    rfl

/-- The vertex map at level `0` is the family of vertices. -/
theorem vertexMap_app_zero {T : Type u} (E : SSet.{u}) (e : T → E _⦋0⦌) (t : T) :
    (vertexMap E e).app (op ⦋0⦌) t = e t := by
  change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (e t) = e t
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _,
    op_id, Functor.map_id_apply]

/-- The two vertices of `Δ[1]`, as a map from the discrete simplicial set on two points. -/
def endpoints : (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) ⟶ (Δ[1] : SSet.{u}) :=
  vertexMap _ fun t => cond t.down (yonedaEquiv (stdSimplex.δ 0)) (yonedaEquiv (stdSimplex.δ 1))

/-- The map `endpoints` from the two vertices into `Δ[1]` is a monomorphism. -/
instance : Mono endpoints.{u} := by
  have h : ∀ n, Mono (endpoints.{u}.app n) := fun n => by
    rw [mono_iff_injective]
    intro t t' htt
    have h0 := congrArg ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op) htt
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h0
    change endpoints.app (op ⦋0⦌) t = endpoints.app (op ⦋0⦌) t' at h0
    rw [endpoints, vertexMap_app_zero, vertexMap_app_zero, stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_one_eq_const, yonedaEquiv_const, yonedaEquiv_const] at h0
    rcases t with ⟨_ | _⟩ <;> rcases t' with ⟨_ | _⟩ <;> first
      | rfl
      | exact absurd (stdSimplex.obj₀Equiv.symm.injective h0) (by decide)
  exact NatTrans.mono_of_mono_app _

/-- A map that lifts against every monomorphism lifts edges with prescribed endpoints. -/
theorem nonempty_edge_of_rlp {E B : SSet.{u}} (ρ : E ⟶ B)
    (hρ : (MorphismProperty.monomorphisms SSet.{u}).rlp ρ) {e₀ e₁ : E _⦋0⦌}
    (ε : SSet.Edge (ρ.app _ e₀) (ρ.app _ e₁)) : Nonempty (SSet.Edge e₀ e₁) := by
  have := hρ endpoints.{u} (inferInstanceAs (Mono endpoints.{u}))
  have sq : CommSq (vertexMap E fun t : ULift.{u} Bool => cond t.down e₁ e₀) endpoints ρ
      (yonedaEquiv.symm ε.edge) := ⟨by
    ext n t
    change ρ.app n (E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (cond t.down e₁ e₀)) =
      (yonedaEquiv.symm ε.edge).app n ((Δ[1] : SSet.{u}).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (cond t.down (yonedaEquiv (stdSimplex.δ 0)) (yonedaEquiv (stdSimplex.δ 1))))
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    congr 1
    rcases t with ⟨_ | _⟩
    · change ρ.app _ e₀ = (yonedaEquiv.symm ε.edge).app _ (yonedaEquiv (stdSimplex.δ 1))
      rw [← yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
        ε.src_eq]
    · change ρ.app _ e₁ = (yonedaEquiv.symm ε.edge).app _ (yonedaEquiv (stdSimplex.δ 0))
      rw [← yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
        ε.tgt_eq]⟩
  have hl : ∀ t : ULift.{u} Bool, sq.lift.app (op ⦋0⦌) (endpoints.app (op ⦋0⦌) t) =
      cond t.down e₁ e₀ := fun t => by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) t) sq.fac_left
    exact h.trans (vertexMap_app_zero _ _ t)
  refine ⟨SSet.Edge.mk (yonedaEquiv sq.lift) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
    have h := hl ⟨false⟩
    rwa [show endpoints.app (op ⦋0⦌) ⟨false⟩ = yonedaEquiv (stdSimplex.δ 1) from
      vertexMap_app_zero _ _ _] at h
  · rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
    have h := hl ⟨true⟩
    rwa [show endpoints.app (op ⦋0⦌) ⟨true⟩ = yonedaEquiv (stdSimplex.δ 0) from
      vertexMap_app_zero _ _ _] at h

/-- Restriction along `i` sends the vertex of a map `k` to the vertex of `i ≫ k`. -/
theorem pre_app_funVertex {A B W : SSet.{u}} (i : A ⟶ B) (k : B ⟶ W) :
    ((MonoidalClosed.pre i).app W).app _ (funVertex k) = funVertex (i ≫ k) := by
  rw [funVertex, ← yonedaEquiv_comp, curry_pre_app, funVertex, ← Category.assoc,
    whiskerRight_fst]
  rfl

/-- An anodyne extension is a weak equivalence: a bijection on homotopy classes of maps into
every Kan complex. -/
theorem weakEquivalences_of_anodyneExtensions {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) : SSet.weakEquivalences i := by
  intro W hW
  have : KanComplex W := hW
  refine ⟨fun g => ?_, fun h h' ⟨H⟩ => ?_⟩
  · have := hi (terminal.from W) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
    have sq : CommSq g i (terminal.from W) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, ⟨by rw [sq.fac_left]; exact SSet.RelativeMorphism.Homotopy.refl _⟩⟩
  · obtain ⟨e⟩ := nonempty_edge_of_rlp _ (rlp_monomorphisms_pre i hi W)
      (e₀ := funVertex h) (e₁ := funVertex h')
      (by rw [pre_app_funVertex, pre_app_funVertex]; exact homotopyEdge H)
    exact ⟨homotopyOfFunEdge e⟩

/-- The inclusion of a horn is a weak equivalence. -/
theorem weakEquivalences_horn_ι {n : ℕ} [NeZero n] (k : Fin (n + 1)) :
    SSet.weakEquivalences (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι :=
  weakEquivalences_of_anodyneExtensions (anodyneExtensions.horn_ι k)

/-- The horn `Λ[2, 1]` is not a Kan complex: a filler of its identity would be a 2-simplex of the
horn with vertices `0`, `1`, `2`. -/
theorem not_kanComplex_horn₂₁ : ¬ KanComplex (Λ[2, 1] : SSet.{u}) := by
  intro hK
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (S := (Λ[2, 1] : SSet.{u})) (n := 1) (i := 1) (𝟙 _)
  have key : ∀ (j : Fin 3) (hj : j ≠ 1),
      stdSimplex.δ j ≫ σ ≫ Λ[2, 1].ι = stdSimplex.{u}.δ j := fun j hj => by
    rw [← horn.ι_ι 1 j hj, Category.assoc, ← Category.assoc Λ[2, 1].ι, ← hσ, Category.id_comp]
  have hx : (yonedaEquiv (σ ≫ Λ[2, 1].ι) : Δ[2] _⦋2⦌) ∈
      (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := (yonedaEquiv σ).2
  obtain ⟨j, hj, hjx⟩ := (mem_horn_iff_notMem_range _ 1).1 hx
  have h2 := congrArg yonedaEquiv (key 2 (by decide))
  have h0 := congrArg yonedaEquiv (key 0 (by decide))
  rw [stdSimplex.yonedaEquiv_δ_comp] at h2 h0
  have a0 := congrArg (fun s : (Δ[2] : SSet.{u}) _⦋1⦌ => s 0) h2
  have a2 := congrArg (fun s : (Δ[2] : SSet.{u}) _⦋1⦌ => s 1) h0
  change (yonedaEquiv (σ ≫ Λ[2, 1].ι) : Δ[2] _⦋2⦌) 0 = 0 at a0
  change (yonedaEquiv (σ ≫ Λ[2, 1].ι) : Δ[2] _⦋2⦌) 2 = 2 at a2
  fin_cases j
  · exact hjx ⟨0, a0⟩
  · exact hj rfl
  · exact hjx ⟨2, a2⟩

open modelCategoryQuillen in
/-- A constant simplicial presheaf that is injectively fibrant is constant at a Kan complex: a
horn of `W` is filled by lifting along the horn inclusion of constant presheaves, which is a
levelwise monomorphism and a levelwise weak equivalence. -/
theorem kanComplex_of_injectiveFibrations_const {C : Type v} [Category.{w} C] (c : C)
    (W : SSet.{u})
    (h : SimplicialPresheaf.injectiveFibrations C (terminal.from ((Functor.const C).obj W))) :
    KanComplex W := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  have hi : (SimplicialPresheaf.injectiveCofibrations C ⊓
      SimplicialPresheaf.injectiveWeakEquivalences C)
      ((Functor.const C).map (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) :=
    ⟨fun _ => inferInstanceAs (Mono (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι),
      fun _ => weakEquivalences_horn_ι i⟩
  have := h _ hi
  have sq : CommSq ((Functor.const C).map t)
      ((Functor.const C).map (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι)
      (terminal.from ((Functor.const C).obj W)) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨⟨{ l := sq.lift.app c
            fac_left := congrArg (fun φ => φ.app c) sq.fac_left
            fac_right := terminal.hom_ext _ _ }⟩⟩

end SSet.KanHomotopy
