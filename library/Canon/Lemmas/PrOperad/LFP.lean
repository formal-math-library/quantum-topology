/-
The simplices of the ∞-operad of locally finitely presentable linear categories.
-/
import Canon.PrTensor.LFPOperad
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.Lemmas.PrOperad.Object

/-!
# Simplices of `LFPOp k`

* `PrTensor.PrOp.Fam.Hom.isCompact_id`, `isCompact_comp`, `isCompact_of_iso`: compact morphisms
  of families are closed under identities, composition and isomorphism.
* `PrTensor.PrOp.Fam.Hom.isCompact_ofObj_iff`, `isCompact_ofFunctor_iff`,
  `isCompact_ofBifunctor_iff`: they are the compact objects, the compact functors and the
  functors of two variables that send two compact objects to a compact object.
* `PrTensor.PrOp.mem_LFPOp_iff_forall_edge`: a simplex of `PrOp k` lies in `LFPOp k` if and
  only if its edges do.
* `PrTensor.PrOp.vertex_mem_LFPOp_iff`, `pt_mem_LFPOp_iff`, `edge_mem_LFPOp_iff`,
  `mem_LFPOp_one_iff`, `mem_LFPOp_two_iff`: the vertices, edges and 2-simplices of `LFPOp k`.
* `PrTensor.PrOp.exists_eq_pt_of_mem_LFPOp`: the vertices of `LFPOp k` over the pointed set
  `⟨1⟩` are the objects of the locally finitely presentable categories.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp

namespace Fam

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The identity of a family preserves compact objects. -/
theorem Hom.isCompact_id (X : PrOp.Fam.{w} k) : Hom.IsCompact (𝟙 X) := fun _ h => h

/-- A composite of two compact morphisms of families is compact. -/
theorem Hom.isCompact_comp {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Hom.IsCompact f) (hg : Hom.IsCompact g) : Hom.IsCompact (f ≫ g) :=
  fun x h => hg _ (hf x h)

/-- A morphism of families with a functor isomorphic to that of a compact one is compact. -/
theorem Hom.isCompact_of_iso {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y}
    (e : Hom.functor f ≅ Hom.functor g) (hf : Hom.IsCompact f) : Hom.IsCompact g := by
  intro x h j
  have := hf x h j
  exact isCardinalPresentable_of_iso (Pi.isoApp (e.app x) j) _

/-- The morphism of an object from the empty family is compact if and only if the object is
compact. -/
theorem Hom.isCompact_ofObj_iff {D : Pr.{w, w, w+1} k} (d : D.carrier) :
    Hom.IsCompact (Hom.ofObj d) ↔ IsFinitelyPresentable.{w} d := by
  refine ⟨fun h => ?_, fun h x _ j => ?_⟩
  · exact h (fun i => i.elim0) (fun i => i.elim0) (0 : Fin 1)
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    exact h

/-- The morphism of a functor of one variable is compact if and only if the functor preserves
compact objects. -/
theorem Hom.isCompact_ofFunctor_iff {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    Hom.IsCompact (Hom.ofFunctor F hF) ↔ Functor.IsCompact.{w} F := by
  refine ⟨fun h c hc => ?_, fun h x hx j => ?_⟩
  · exact h (fun _ => c) (fun _ => hc) (0 : Fin 1)
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    exact h _ (hx 0)

/-- The morphism of a functor of two variables is compact if and only if the functor sends two
compact objects to a compact object. -/
theorem Hom.isCompact_ofBifunctor_iff {A B D : Pr.{w, w, w+1} k}
    (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (h₁ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b))
    (h₂ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.obj a)) :
    Hom.IsCompact (Hom.ofBifunctor T h₁ h₂) ↔
      ∀ a b, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
        IsFinitelyPresentable.{w} ((T.obj a).obj b) := by
  refine ⟨fun h a b ha hb => ?_, fun h x hx j => ?_⟩
  · exact h (Fin.cons (α := fun i : Fin 2 => (pair A B).cat i) a (Fin.cons b fun i => i.elim0))
      (Fin.cons ha (Fin.cons hb fun i => i.elim0)) (0 : Fin 1)
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    exact h _ _ (hx (0 : Fin 2)) (hx (1 : Fin 2))

end Fam

/-- The identity operator acts trivially on the simplices of `PrOp k`. -/
theorem map_id_op_apply {n : SimplexCategory} (s : (PrOp.{w} k).obj (op n)) :
    (PrOp.{w} k).map (𝟙 n).op s = s := by
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The morphism that the edge of a morphism of families stands for is compact if and only if
the morphism is. -/
theorem isCompact_hom_edge_iff {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    Fam.Hom.IsCompact (hom (edge f)) ↔ Fam.Hom.IsCompact f := by
  have h : ∀ {X' Y' : PrOp.Fam.{w} k} (g : X' ⟶ Y'), edge g = edge f →
      (Fam.Hom.IsCompact g ↔ Fam.Hom.IsCompact f) := by
    intro X' Y' g hg
    have h₁ := congrArg ((PrOp.{w} k).δ 1) hg
    have h₀ := congrArg ((PrOp.{w} k).δ 0) hg
    rw [δ_one_edge, δ_one_edge] at h₁
    rw [δ_zero_edge, δ_zero_edge] at h₀
    obtain rfl := vertex_injective h₁
    obtain rfl := vertex_injective h₀
    rw [edge_injective hg]
  exact h _ (edge_hom _)

/-- The degenerate edge at a vertex is compact. -/
theorem isCompact_hom_σ_zero (v : (PrOp.{w} k) _⦋0⦌) :
    Fam.Hom.IsCompact (hom ((PrOp.{w} k).σ 0 v)) := by
  rw [← vertex_family v, σ_zero_vertex]
  exact (isCompact_hom_edge_iff _).2 (Fam.Hom.isCompact_id _)

/-- The only operator from `⦋1⦌` to `⦋0⦌` sends a vertex to its degenerate edge. -/
theorem map_to_zero_eq_σ (e : ⦋1⦌ ⟶ ⦋0⦌) (v : (PrOp.{w} k) _⦋0⦌) :
    (PrOp.{w} k).map e.op v = (PrOp.{w} k).σ 0 v := by
  obtain rfl : e = SimplexCategory.σ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))
  rfl

/-- A vertex of `PrOp k` lies in `LFPOp k` if and only if the categories of its family are
locally finitely presentable. -/
theorem mem_LFPOp_zero_iff (v : (PrOp.{w} k) _⦋0⦌) :
    v ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ↔
      ∀ i, IsLocallyFinitelyPresentable.{w} ((family v).cat i) := by
  constructor
  · intro hs
    have h := hs.1 (𝟙 ⦋0⦌)
    rw [map_id_op_apply] at h
    exact h
  · refine fun h => ⟨fun u => ?_, fun e => ?_⟩
    · rw [SimplexCategory.hom_zero_zero u, map_id_op_apply]
      exact h
    · rw [map_to_zero_eq_σ]
      exact isCompact_hom_σ_zero v

/-- The vertex of a family lies in `LFPOp k` if and only if the categories of the family are
locally finitely presentable. -/
theorem vertex_mem_LFPOp_iff (X : PrOp.Fam.{w} k) :
    vertex X ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ↔
      ∀ i, IsLocallyFinitelyPresentable.{w} (X.cat i) :=
  mem_LFPOp_zero_iff (vertex X)

/-- The object of a category lies in `LFPOp k` if and only if the category is locally finitely
presentable. -/
theorem pt_mem_LFPOp_iff (C : Pr.{w, w, w+1} k) :
    pt C ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ↔ IsLocallyFinitelyPresentable.{w} C.carrier :=
  (vertex_mem_LFPOp_iff (Fam.single C)).trans ⟨fun h => h 0, fun h _ => h⟩

/-- A vertex of `LFPOp k` over the pointed set `⟨1⟩` is the object of a locally finitely
presentable category. -/
theorem exists_eq_pt_of_mem_LFPOp (v : (PrOp.{w} k) _⦋0⦌) (hv : v ∈ (LFPOp.{w} k).obj (op ⦋0⦌))
    (h : (proj k).app _ v = InfinityCat.NFin.pt 1) :
    ∃ C : Pr.{w, w, w+1} k, IsLocallyFinitelyPresentable.{w} C.carrier ∧ v = pt C := by
  obtain ⟨C, rfl⟩ := exists_eq_pt_of_proj_app_eq v h
  exact ⟨C, (pt_mem_LFPOp_iff C).1 hv, rfl⟩

/-- A simplex of `PrOp k` lies in `LFPOp k` if and only if all its edges, the degenerate ones
included, do. -/
theorem mem_LFPOp_iff_forall_edge {d : SimplexCategoryᵒᵖ} (s : (PrOp.{w} k).obj d) :
    s ∈ (LFPOp.{w} k).obj d ↔
      ∀ e : ⦋1⦌ ⟶ d.unop, (PrOp.{w} k).map e.op s ∈ (LFPOp.{w} k).obj (op ⦋1⦌) := by
  refine ⟨fun hs e => (LFPOp.{w} k).map e.op hs, fun h => ⟨fun v => ?_, fun e => ?_⟩⟩
  · have h' := (h (SimplexCategory.σ 0 ≫ v)).1 (SimplexCategory.δ 0)
    rw [← Functor.map_comp_apply, ← op_comp, ← Category.assoc,
      SimplexCategory.δ_comp_σ_self' (H := Fin.castSucc_zero.symm), Category.id_comp] at h'
    exact h'
  · have h' := (h e).2 (𝟙 ⦋1⦌)
    rw [map_id_op_apply] at h'
    exact h'

/-- An edge of `PrOp k` lies in `LFPOp k` if and only if its two ends do and its morphism of
families preserves compact objects. -/
theorem mem_LFPOp_one_iff (E : (PrOp.{w} k) _⦋1⦌) :
    E ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔
      (PrOp.{w} k).δ 1 E ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ∧
        (PrOp.{w} k).δ 0 E ∈ (LFPOp.{w} k).obj (op ⦋0⦌) ∧ Fam.Hom.IsCompact (hom E) := by
  constructor
  · intro hs
    have h := hs.2 (𝟙 ⦋1⦌)
    rw [map_id_op_apply] at h
    exact ⟨(LFPOp.{w} k).map (SimplexCategory.δ 1).op hs,
      (LFPOp.{w} k).map (SimplexCategory.δ 0).op hs, h⟩
  · rintro ⟨h1, h0, hc⟩
    have hv : ∀ v : ⦋0⦌ ⟶ ⦋1⦌, (PrOp.{w} k).map v.op E ∈ (LFPOp.{w} k).obj (op ⦋0⦌) := by
      intro v
      obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      fin_cases a
      · exact (show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ 1 by decide) ▸ h1
      · exact (show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ 0 by decide) ▸ h0
    refine ⟨fun v => (mem_LFPOp_zero_iff _).1 (hv v), fun e => ?_⟩
    have he : e = 𝟙 ⦋1⦌ ∨ ∃ v : ⦋0⦌ ⟶ ⦋1⦌, e = SimplexCategory.σ 0 ≫ v := by
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, e.toOrderHom 0 = a := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin 2, e.toOrderHom 1 = b := ⟨_, rfl⟩
      have : a ≤ b := ha ▸ hb ▸ e.toOrderHom.monotone (Fin.zero_le _)
      rcases eq_or_lt_of_le this with rfl | hlt
      · refine Or.inr ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ a, ?_⟩
        ext i : 3
        fin_cases i
        · exact ha
        · exact hb
      · refine Or.inl ?_
        ext i : 3
        fin_cases i
        · exact ha.trans (Fin.ext (show (a : ℕ) = 0 by
            have := b.isLt; have : (a : ℕ) < b := hlt; omega))
        · exact hb.trans (Fin.ext (show (b : ℕ) = 1 by
            have := b.isLt; have : (a : ℕ) < b := hlt; omega))
    rcases he with rfl | ⟨v, rfl⟩
    · rw [map_id_op_apply]
      exact hc
    · rw [op_comp, Functor.map_comp_apply]
      exact isCompact_hom_σ_zero _

/-- The edge of a morphism of families lies in `LFPOp k` if and only if the categories of its
source and of its target are locally finitely presentable and the morphism preserves compact
objects. -/
theorem edge_mem_LFPOp_iff {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    edge f ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ↔
      (∀ i, IsLocallyFinitelyPresentable.{w} (X.cat i)) ∧
        (∀ j, IsLocallyFinitelyPresentable.{w} (Y.cat j)) ∧ Fam.Hom.IsCompact f := by
  refine (mem_LFPOp_one_iff _).trans (and_congr ?_ (and_congr ?_ (isCompact_hom_edge_iff f)))
  · rw [δ_one_edge, vertex_mem_LFPOp_iff]
  · rw [δ_zero_edge, vertex_mem_LFPOp_iff]

/-- A 2-simplex of `PrOp k` lies in `LFPOp k` if and only if its edges from the first vertex
to the second and from the second to the last do: the third edge is isomorphic to their
composite, so it is compact with them. -/
theorem mem_LFPOp_two_iff (σ : (PrOp.{w} k) _⦋2⦌) :
    σ ∈ (LFPOp.{w} k).obj (op ⦋2⦌) ↔
      (PrOp.{w} k).δ 2 σ ∈ (LFPOp.{w} k).obj (op ⦋1⦌) ∧
        (PrOp.{w} k).δ 0 σ ∈ (LFPOp.{w} k).obj (op ⦋1⦌) := by
  refine ⟨fun hs => ⟨(LFPOp.{w} k).map (SimplexCategory.δ 2).op hs,
    (LFPOp.{w} k).map (SimplexCategory.δ 0).op hs⟩, ?_⟩
  rintro ⟨h2, h0⟩
  have h1 : (PrOp.{w} k).δ 1 σ ∈ (LFPOp.{w} k).obj (op ⦋1⦌) := by
    obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y),
        (PrOp.{w} k).δ 2 σ = edge f := ⟨_, _, hom _, (edge_hom _).symm⟩
    obtain ⟨Y', Z, g, hg⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y),
        (PrOp.{w} k).δ 0 σ = edge f := ⟨_, _, hom _, (edge_hom _).symm⟩
    obtain ⟨X', Z', h, hh⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y),
        (PrOp.{w} k).δ 1 σ = edge f := ⟨_, _, hom _, (edge_hom _).symm⟩
    have e₁ := SSet.δ_comp_δ_self_apply (S := PrOp.{w} k) (i := (1 : Fin 2)) σ
    have e₀ := SSet.δ_comp_δ_self_apply (S := PrOp.{w} k) (i := (0 : Fin 2)) σ
    have e₂ := SSet.δ_comp_δ_apply (S := PrOp.{w} k) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.zero_le _) σ
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
      hf, hg, hh, δ_one_edge, δ_zero_edge] at e₁ e₀ e₂
    have e₁' := vertex_injective e₁
    have e₀' := vertex_injective e₀
    have e₂' := vertex_injective e₂
    subst e₁' e₀' e₂'
    rw [hf] at h2
    rw [hg] at h0
    rw [edge_mem_LFPOp_iff] at h2 h0
    obtain ⟨-, ⟨i⟩⟩ := (exists_two_simplex_iff_comp f g h).1 ⟨σ, hf, hg, hh⟩
    rw [hh]
    exact (edge_mem_LFPOp_iff h).2 ⟨h2.1, h0.2.1, Fam.Hom.isCompact_of_iso
      (f := f ≫ g) i.symm (Fam.Hom.isCompact_comp h2.2.2 h0.2.2)⟩
  rw [mem_LFPOp_iff_forall_edge]
  intro e
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, e.toOrderHom 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, e.toOrderHom 1 = b := ⟨_, rfl⟩
  have hab : a ≤ b := ha ▸ hb ▸ e.toOrderHom.monotone (Fin.zero_le _)
  have key : ∀ {u : ⦋1⦌ ⟶ ⦋2⦌}, u.toOrderHom 0 = a → u.toOrderHom 1 = b → e = u := by
    intro u hua hub
    ext i : 3
    fin_cases i
    · exact ha.trans hua.symm
    · exact hb.trans hub.symm
  fin_cases a <;> fin_cases b
  · rw [key (u := (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) ≫ SimplexCategory.δ 2) rfl rfl,
      op_comp, Functor.map_comp_apply]
    exact (LFPOp.{w} k).map _ h2
  · rw [key (u := SimplexCategory.δ 2) rfl rfl]
    exact h2
  · rw [key (u := SimplexCategory.δ 1) rfl rfl]
    exact h1
  · exact absurd hab (by decide)
  · rw [key (u := (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) ≫ SimplexCategory.δ 0) rfl rfl,
      op_comp, Functor.map_comp_apply]
    exact (LFPOp.{w} k).map _ h0
  · rw [key (u := SimplexCategory.δ 0) rfl rfl]
    exact h0
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · rw [key (u := (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) ≫ SimplexCategory.δ 0) rfl rfl,
      op_comp, Functor.map_comp_apply]
    exact (LFPOp.{w} k).map _ h0

end PrOp

end PrTensor
