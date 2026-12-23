import Canon.AlgebraicTopology.Theta.SegalSheaf
import Canon.Lemmas.AlgebraicTopology.Theta.ThetaOne

/-!
# The nerve `Bℕ` is a univalent Segal sheaf on `Θ₁`

The nerve `Bℕ` of the monoid of natural numbers, a presheaf of discrete spaces on `Θ₁`, carries
every Segal covering to a pullback and the univalence diagram to a limit: it is a univalent
Segal sheaf.
-/

universe u

namespace Canon.Models.NatDeloopingTheta

open CategoryTheory Limits Opposite Simplicial unitInterval
open CategoryTheory.Theta

/-- Paths in a discrete space are constant, so `C(I, D)` is discrete. -/
scoped instance discreteTopology_pathSpace {D : Type*} [TopologicalSpace D] [DiscreteTopology D] :
    DiscreteTopology C(I, D) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun f => ?_
  have hf : ∀ t, f t = f 0 := fun t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) f.continuous
  convert ContinuousMap.isOpen_setOfPred_mapsTo (X := I) isCompact_univ
    (isOpen_discrete {f 0}) using 1
  ext g
  refine ⟨fun h t _ => ?_, fun h => ContinuousMap.ext fun t => ?_⟩
  · rw [Set.mem_singleton_iff.1 h]; exact hf t
  · rw [hf, show g t = f 0 from h (Set.mem_univ t)]

/-- The Delta-generated coreflection of a discrete space is discrete. -/
scoped instance discreteTopology_toDeltaGenerated (B : TopCat.{u}) [DiscreteTopology B] :
    DiscreteTopology (TopCat.toDeltaGenerated.obj B) :=
  discreteTopology_iff_isOpen_singleton.2 fun x =>
    (isOpen_discrete ({x} : Set B)).preimage Topology.WithGeneratedByTopology.continuous_equiv

/-- The spaces of simplices of `Bℕ` are discrete. -/
scoped instance discreteTopology_natNerve (T : (Theta 1)ᵒᵖ) :
    DiscreteTopology (natNerve.obj T) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))

variable {n : ℕ}

/-- A presheaf of discrete spaces whose Segal comparisons are bijections is a Segal sheaf. -/
theorem isSegalSheaf_of_bijective (F : (Theta n)ᵒᵖ ⥤ TopCat.{u}) [∀ T, DiscreteTopology (F.obj T)]
    (h : ∀ sq, Theta.IsSegalCovering sq → Function.Bijective (homotopyPullbackComparison F sq)) :
    IsSegalSheaf F :=
  fun sq hsq => weq_of_bijective _ (h sq hsq)

/-- `Bℕ` is a Segal sheaf on `Θ₁`: a simplex is glued uniquely from its restrictions to the two
sides of a Segal covering, through the lengths `P v` of the edges from a base vertex. -/
theorem natNerve_isSegalSheaf : IsSegalSheaf natNerve := by
  refine isSegalSheaf_of_bijective _ fun sq hsq => ⟨fun x y hxy => ?_, fun p => ?_⟩
  · have h₂ : ∀ i j, edge x (vertexMap sq.f₂₄ i) (vertexMap sq.f₂₄ j) =
        edge y (vertexMap sq.f₂₄ i) (vertexMap sq.f₂₄ j) := fun i j =>
      congrArg (fun p => edge p.1.2.1 i j) hxy
    have h₃ : ∀ i j, edge x (vertexMap sq.f₃₄ i) (vertexMap sq.f₃₄ j) =
        edge y (vertexMap sq.f₃₄ i) (vertexMap sq.f₃₄ j) := fun i j =>
      congrArg (fun p => edge p.1.2.2 i j) hxy
    have ho : vertexMap sq.f₂₄ (vertexMap sq.f₁₂ 0) = vertexMap sq.f₃₄ (vertexMap sq.f₁₃ 0) :=
      congrArg (fun φ => vertexMap φ 0) sq.fac
    have hb : ∀ v, edge x (vertexMap sq.f₂₄ (vertexMap sq.f₁₂ 0)) v =
        edge y (vertexMap sq.f₂₄ (vertexMap sq.f₁₂ 0)) v := fun v => by
      rcases vertex_cover hsq v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact h₂ _ _
      · rw [ho]; exact h₃ _ _
    refine natNerve_ext fun u v => ?_
    have ex := edge_add x (vertexMap sq.f₂₄ (vertexMap sq.f₁₂ 0)) u v
    have ey := edge_add y (vertexMap sq.f₂₄ (vertexMap sq.f₁₂ 0)) u v
    have := hb u
    have := hb v
    omega
  · obtain ⟨⟨γ, a, b⟩, h0, h1⟩ := p
    have w : natNerve.map sq.f₁₂.op a = natNerve.map sq.f₁₃.op b :=
      h0.symm.trans ((path_const γ 1).symm.trans h1)
    have wc : ∀ c c', edge a (vertexMap sq.f₁₂ c) (vertexMap sq.f₁₂ c') =
        edge b (vertexMap sq.f₁₃ c) (vertexMap sq.f₁₃ c') := fun c c' =>
      congrArg (fun y : natNerve.obj (op sq.X₁) => edge y c c') w
    classical
    let o₂ := vertexMap sq.f₁₂ 0
    let o₃ := vertexMap sq.f₁₃ 0
    let P : vertices sq.X₄ → ℤ := fun v =>
      if h : ∃ a', vertexMap sq.f₂₄ a' = v then edge a o₂ h.choose
      else if h' : ∃ b', vertexMap sq.f₃₄ b' = v then edge b o₃ h'.choose else 0
    have hP₂ : ∀ a', P (vertexMap sq.f₂₄ a') = edge a o₂ a' := fun a' => by
      change (if h : _ then _ else _) = _
      rw [dif_pos ⟨a', rfl⟩]
      exact congrArg (edge a o₂) (vertexMap_injective hsq.2.2.2.1
        (⟨a', rfl⟩ : ∃ a'', vertexMap sq.f₂₄ a'' = vertexMap sq.f₂₄ a').choose_spec)
    have hP₃ : ∀ b', P (vertexMap sq.f₃₄ b') = edge b o₃ b' := fun b' => by
      change (if h : _ then _ else _) = _
      by_cases h : ∃ a', vertexMap sq.f₂₄ a' = vertexMap sq.f₃₄ b'
      · rw [dif_pos h]
        obtain ⟨c, hc₁, hc₂⟩ := vertex_glue hsq _ _ h.choose_spec
        rw [← hc₁, wc 0 c, hc₂]
      · rw [dif_neg h, dif_pos ⟨b', rfl⟩]
        exact congrArg (edge b o₃) (vertexMap_injective hsq.2.2.2.2.1
          (⟨b', rfl⟩ : ∃ b'', vertexMap sq.f₃₄ b'' = vertexMap sq.f₃₄ b').choose_spec)
    have ho : vertexMap sq.f₂₄ o₂ = vertexMap sq.f₃₄ o₃ :=
      congrArg (fun φ => vertexMap φ 0) sq.fac
    have hA : ∀ a₁ a₂, vertexMap sq.f₂₄ a₁ ≤ vertexMap sq.f₂₄ a₂ →
        P (vertexMap sq.f₂₄ a₁) ≤ P (vertexMap sq.f₂₄ a₂) := fun a₁ a₂ h => by
      rw [hP₂, hP₂]
      have := edge_add a o₂ a₁ a₂
      have := edge_nonneg a (le_of_vertexMap_le hsq.2.2.2.1 h)
      omega
    have hB : ∀ b₁ b₂, vertexMap sq.f₃₄ b₁ ≤ vertexMap sq.f₃₄ b₂ →
        P (vertexMap sq.f₃₄ b₁) ≤ P (vertexMap sq.f₃₄ b₂) := fun b₁ b₂ h => by
      rw [hP₃, hP₃]
      have := edge_add b o₃ b₁ b₂
      have := edge_nonneg b (le_of_vertexMap_le hsq.2.2.2.2.1 h)
      omega
    have hmono : ∀ u v, u ≤ v → P u ≤ P v := fun u v huv => by
      have hAB : ∀ a₁ b₂, vertexMap sq.f₂₄ a₁ ≤ vertexMap sq.f₃₄ b₂ →
          P (vertexMap sq.f₂₄ a₁) ≤ P (vertexMap sq.f₃₄ b₂) := fun a₁ b₂ h => by
        by_cases hu : ∃ b₁, vertexMap sq.f₃₄ b₁ = vertexMap sq.f₂₄ a₁
        · obtain ⟨b₁, hb₁⟩ := hu
          rw [← hb₁] at h ⊢
          exact hB _ _ h
        by_cases hv : ∃ a₂, vertexMap sq.f₂₄ a₂ = vertexMap sq.f₃₄ b₂
        · obtain ⟨a₂, ha₂⟩ := hv
          rw [← ha₂] at h ⊢
          exact hA _ _ h
        have h₁ : vertexMap sq.f₂₄ a₁ < vertexMap sq.f₂₄ o₂ := by
          rw [ho]; exact lt_of_not_mem_of_le hsq.2.2.2.2.1 hu h o₃
        have h₂ : vertexMap sq.f₃₄ o₃ < vertexMap sq.f₃₄ b₂ := by
          rw [← ho]; exact lt_of_not_mem_of_ge hsq.2.2.2.1 hv h o₂
        have := hA _ _ h₁.le
        have := hB _ _ h₂.le
        have := congrArg P ho
        omega
      have hBA : ∀ b₁ a₂, vertexMap sq.f₃₄ b₁ ≤ vertexMap sq.f₂₄ a₂ →
          P (vertexMap sq.f₃₄ b₁) ≤ P (vertexMap sq.f₂₄ a₂) := fun b₁ a₂ h => by
        by_cases hu : ∃ a₁, vertexMap sq.f₂₄ a₁ = vertexMap sq.f₃₄ b₁
        · obtain ⟨a₁, ha₁⟩ := hu
          rw [← ha₁] at h ⊢
          exact hA _ _ h
        by_cases hv : ∃ b₂, vertexMap sq.f₃₄ b₂ = vertexMap sq.f₂₄ a₂
        · obtain ⟨b₂, hb₂⟩ := hv
          rw [← hb₂] at h ⊢
          exact hB _ _ h
        have h₁ : vertexMap sq.f₃₄ b₁ < vertexMap sq.f₃₄ o₃ := by
          rw [← ho]; exact lt_of_not_mem_of_le hsq.2.2.2.1 hu h o₂
        have h₂ : vertexMap sq.f₂₄ o₂ < vertexMap sq.f₂₄ a₂ := by
          rw [ho]; exact lt_of_not_mem_of_ge hsq.2.2.2.2.1 hv h o₃
        have := hB _ _ h₁.le
        have := hA _ _ h₂.le
        have := congrArg P ho
        omega
      rcases vertex_cover hsq u with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases vertex_cover hsq v with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
      exacts [hA _ _ huv, hAB _ _ huv, hBA _ _ huv, hB _ _ huv]
    let x : natNerve.obj (op sq.X₄) := (⟨fun u v => P v - P u, fun _ _ _ => by ring,
      fun u v h => by show 0 ≤ P v - P u; have := hmono u v h; omega⟩ : NatSimplex (vertices sq.X₄))
    have e₂ : natNerve.map sq.f₂₄.op x = a := natNerve_ext fun i j => by
      change P (vertexMap sq.f₂₄ j) - P (vertexMap sq.f₂₄ i) = _
      rw [hP₂, hP₂]
      have := edge_add a o₂ i j
      omega
    have e₃ : natNerve.map sq.f₃₄.op x = b := natNerve_ext fun i j => by
      change P (vertexMap sq.f₃₄ j) - P (vertexMap sq.f₃₄ i) = _
      rw [hP₃, hP₃]
      have := edge_add b o₃ i j
      omega
    refine ⟨x, Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (Prod.ext e₂ e₃))⟩
    change natNerve.map sq.f₁₂.op (natNerve.map sq.f₂₄.op x) = γ t
    rw [e₂]
    exact h0.symm.trans (path_const γ t).symm

/-- `Bℕ` is univalent: at Rezk's univalence diagram `[3] ⊃ {0<2}, {1<3} → [0]`, a `3`-simplex
whose edges `0 → 2` and `1 → 3` have length `0` is degenerate, since lengths are `≥ 0` (the only
invertible element of `ℕ` is `0`). -/
theorem natNerve_isUnivalentSegalSheaf : IsUnivalentSegalSheaf natNerve := by
  refine ⟨natNerve_isSegalSheaf, fun G hG => ?_⟩
  obtain ⟨-, he | ⟨G', hG', -⟩⟩ := hG
  swap
  · exact hG'.elim
  obtain ⟨e⟩ := he
  have hs : ∀ j, Subsingleton (vertices
      ((SimplexCategory.univalenceDiagram ⋙ Theta.horizontal 0).obj j)) →
      Subsingleton (natNerve.obj (op (G.obj j))) := fun j _ => by
    have := subsingleton_vertices_of_iso (e.app j)
    exact NatSimplex.subsingleton
  have hstar := hs .star (inferInstanceAs (Subsingleton (Fin 1)))
  have hr : ∀ b, Subsingleton (natNerve.obj (op (G.obj (.of (.right (some b)))))) := fun b =>
    hs _ (inferInstanceAs (Subsingleton (Fin 1)))
  refine weq_of_bijective _ ⟨fun x y _ => Subsingleton.elim x y, fun p => ?_⟩
  obtain ⟨⟨x, γ⟩, hγ⟩ := p
  have hl : ∀ b i j, edge (natNerve.map (G.map (WithTerminal.incl.map
      (WalkingMultispan.Hom.fst (J := Theta.univalenceShape) b))).op (x none)) i j = 0 :=
    fun b i j => by
      have h0 := (hγ b).1
      have h1 := (hγ b).2
      rw [path_const (γ b) 1] at h1
      have h := congrArg (fun z => edge z i j) (h0.symm.trans h1)
      refine h.trans ?_
      change edge (x (some b)) (vertexMap _ i) (vertexMap _ j) = 0
      rw [@Subsingleton.elim _ (hr b) (x (some b)) (NatSimplex.zero _)]
      rfl
  let y := natNerve.map (e.inv.app (.of (.right none))).op (x none)
  have hy : ∀ (b : Bool) (i j : Fin 2), edge y
      (vertexMap ((SimplexCategory.univalenceDiagram ⋙ Theta.horizontal 0).map
        (WithTerminal.incl.map (WalkingMultispan.Hom.fst (J := Theta.univalenceShape) b))) i)
      (vertexMap ((SimplexCategory.univalenceDiagram ⋙ Theta.horizontal 0).map
        (WithTerminal.incl.map (WalkingMultispan.Hom.fst (J := Theta.univalenceShape) b))) j) =
      0 := fun b i j => by
    have nat := e.inv.naturality
      (WithTerminal.incl.map (WalkingMultispan.Hom.fst (J := Theta.univalenceShape) b))
    have hv := fun k => congrArg (fun φ => vertexMap φ k) nat
    exact (congrArg₂ (edge (x none)) (hv i) (hv j)).trans
      (hl b (vertexMap (e.inv.app _) i) (vertexMap (e.inv.app _) j))
  let y' : NatSimplex (Fin 4) := y
  have y02 : y'.1 0 2 = 0 := hy false 0 1
  have y13 : y'.1 1 3 = 0 := hy true 0 1
  have hy0 : ∀ k, y'.1 0 k = 0 := by
    have a1 := y'.2.1 0 1 2
    have a2 := y'.2.1 1 2 3
    have a3 := y'.2.1 0 2 3
    have a4 := y'.2.1 0 1 3
    have p1 := y'.2.2 0 1 (by decide)
    have p2 := y'.2.2 1 2 (by decide)
    have p3 := y'.2.2 2 3 (by decide)
    have s0 := y'.self 0
    have e01 : y'.1 0 1 = 0 := by omega
    have e03 : y'.1 0 3 = 0 := by omega
    intro k
    fin_cases k
    exacts [s0, e01, y02, e03]
  have hx : ∀ i j, edge (x none) i j = 0 := fun i j => by
    have h : ∀ z, vertexMap (e.inv.app (.of (.right none)))
        (vertexMap (e.hom.app (.of (.right none))) z) = z := fun z => by
      change vertexMap (e.hom.app _ ≫ e.inv.app _) z = z
      rw [e.hom_inv_id_app]
      rfl
    have a := y'.2.1 0 (vertexMap (e.hom.app (.of (.right none))) i)
      (vertexMap (e.hom.app (.of (.right none))) j)
    have key : y'.1 (vertexMap (e.hom.app (.of (.right none))) i)
        (vertexMap (e.hom.app (.of (.right none))) j) = edge (x none) i j :=
      congrArg₂ (edge (x none)) (h i) (h j)
    have := hy0 (vertexMap (e.hom.app (.of (.right none))) i)
    have := hy0 (vertexMap (e.hom.app (.of (.right none))) j)
    omega
  have hxn : x none = NatSimplex.zero _ := natNerve_ext hx
  refine ⟨NatSimplex.zero _, Subtype.ext (Prod.ext (funext fun r => ?_)
    (funext fun b => ContinuousMap.ext fun t => ?_))⟩
  · rcases r with _ | b
    · exact hxn.symm
    · exact Subsingleton.elim (α := natNerve.obj (op (G.obj (.of (.right (some b)))))) _ _
  · have h0 := (hγ b).1
    refine natNerve_ext fun i j => ?_
    change (0 : ℤ) = edge (γ b t) i j
    rw [path_const (γ b) t]
    exact ((congrArg (fun z => edge z i j) h0).trans (hl b i j)).symm

end Canon.Models.NatDeloopingTheta
