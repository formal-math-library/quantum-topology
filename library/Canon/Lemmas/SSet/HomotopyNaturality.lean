import Canon.CategoryTheory.Presentable.DGCategory.Coherence
import Canon.Lemmas.SSet.NerveAction

/-!
# Homotopies are natural in the homotopy category

The components of a homotopy between maps of simplicial sets are natural for edges, as morphisms of
the homotopy category. On a nerve they are natural for morphisms. On the classifying space of a
group they are elements of the group, and on the nerve of a partial order an invertible component is
an equality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.Truncated.HomotopyCategory

namespace AdditionalLemmas

variable {C M X Y : SSet.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- The two ways around the square `e × f` agree. -/
theorem mapClass_comp_comm (t : C ⊗ M ⟶ Y) {x x' : C _⦋0⦌} {m m' : M _⦋0⦌} (e : Edge x x')
    (f : Edge m m') : mapClass t e (.id m) ≫ mapClass t (.id x') f =
      mapClass t (.id x) f ≫ mapClass t e (.id m') :=
  ((hoMap t).map_comp (Prod.mkHom (edgeClass e) (𝟙 (mk (V := (truncation 2).obj M) m)))
    (Prod.mkHom (𝟙 (mk (V := (truncation 2).obj C) x')) (edgeClass f))).symm.trans
      ((congrArg (hoMap t).map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))).trans ((hoMap t).map_comp
          (Prod.mkHom (𝟙 (mk (V := (truncation 2).obj C) x)) (edgeClass f))
            (Prod.mkHom (edgeClass e) (𝟙 (mk (V := (truncation 2).obj M) m')))))

/-- Whether a square of edges commutes in the homotopy category depends only on their simplices. -/
theorem edgeClass_comp_eq_of_edge {a b c d a' b' c' d' : Y _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge b d}
    {e₃ : Edge a c} {e₄ : Edge c d} {e₁' : Edge a' b'} {e₂' : Edge b' d'} {e₃' : Edge a' c'}
    {e₄' : Edge c' d'} (h : edgeClass e₁' ≫ edgeClass e₂' = edgeClass e₃' ≫ edgeClass e₄')
    (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge) (h₃ : e₃.edge = e₃'.edge)
    (h₄ : e₄.edge = e₄'.edge) : edgeClass e₁ ≫ edgeClass e₂ = edgeClass e₃ ≫ edgeClass e₄ := by
  obtain rfl : a = a' := by rw [← e₁.src_eq, h₁, e₁'.src_eq]
  obtain rfl : b = b' := by rw [← e₁.tgt_eq, h₁, e₁'.tgt_eq]
  obtain rfl : c = c' := by rw [← e₃.tgt_eq, h₃, e₃'.tgt_eq]
  obtain rfl : d = d' := by rw [← e₂.tgt_eq, h₂, e₂'.tgt_eq]
  rwa [Edge.ext h₁, Edge.ext h₂, Edge.ext h₃, Edge.ext h₄]

/-- The components of a homotopy are natural in the homotopy category. -/
theorem edgeClass_naturality {f g : X ⟶ Y} (H : Homotopy f g) {x y : X _⦋0⦌} (e : Edge x y) :
    edgeClass (e.map f) ≫ edgeClass (H.component y) =
      edgeClass (H.component x) ≫ edgeClass (e.map g) := by
  refine edgeClass_comp_eq_of_edge
    (mapClass_comp_comm H.h e (Edge.mk' (stdSimplex.objMk₁ 1))) ?_ rfl rfl ?_
  · refine (congrArg (fun k : X ⟶ Y => k.app _ e.edge) H.h₀).symm.trans
      (congrArg (fun v : Δ[1] _⦋1⦌ => H.h.app _ (e.edge, v)) ?_)
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  · refine (congrArg (fun k : X ⟶ Y => k.app _ e.edge) H.h₁).symm.trans ?_
    rfl

variable {F : Type u} [Category.{u} F]

/-- A square of edges of a nerve commutes in the homotopy category exactly if it does in `F`. -/
theorem edgeClass_comp_nerve_iff {a b c d : (nerve F) _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge b d}
    {e₃ : Edge a c} {e₄ : Edge c d} : edgeClass e₁ ≫ edgeClass e₂ = edgeClass e₃ ≫ edgeClass e₄ ↔
      nerve.homEquiv e₁ ≫ nerve.homEquiv e₂ = nerve.homEquiv e₃ ≫ nerve.homEquiv e₄ := by
  refine (Eq.congr (NerveAction.homMk_comp_nerve e₁ e₂) (NerveAction.homMk_comp_nerve e₃ e₄)).trans
    ((NerveAction.homMk_eq_iff _ _).trans ?_)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The components of a homotopy between maps to a nerve are natural. -/
theorem homEquiv_naturality {f g : X ⟶ nerve F} (H : Homotopy f g) {x y : X _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv (e.map f) ≫ nerve.homEquiv (H.component y) =
      nerve.homEquiv (H.component x) ≫ nerve.homEquiv (e.map g) :=
  edgeClass_comp_nerve_iff.1 (edgeClass_naturality H e)

/-- A constant map sends each vertex to the same vertex. -/
theorem const_app_zero (y : Y _⦋0⦌) (x : X _⦋0⦌) : (const y : X ⟶ Y).app _ x = y := by
  rw [const_app, Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  exact ConcreteCategory.congr_hom (Y.map_id _) y

/-- A constant map sends each edge to a degenerate edge. -/
theorem const_app_one (y : Y _⦋0⦌) (s : X _⦋1⦌) : (const y : X ⟶ Y).app _ s = Y.σ 0 y := by
  rw [const_app, Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]
  rfl

/-- The ends of an invertible edge of the nerve of a partial order are equal. -/
theorem eq_of_invStruct {P : Type u} [PartialOrder P] {x y : (nerve P) _⦋0⦌} {e : Edge x y}
    (h : Nonempty e.InvStruct) : x = y :=
  nerveEquiv.injective ((leOfHom (nerve.homEquiv e)).antisymm
    (leOfHom (nerve.homEquiv h.some.inv)))

section Group

variable {G : Type}

/-- The classifying space of a monoid has one vertex. -/
instance [Monoid G] : Subsingleton ((nerve (SingleObj G)) _⦋0⦌) := nerveEquiv.subsingleton

/-- The element of a monoid that an edge of its classifying space is. -/
def element [Monoid G] {x y : (nerve (SingleObj G)) _⦋0⦌} (e : Edge x y) : G := nerve.homEquiv e

/-- Edges with the same simplex are the same element. -/
theorem element_eq_of_edge [Monoid G] {x y x' y' : (nerve (SingleObj G)) _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : e.edge = e'.edge) : element e = element e' := by
  obtain rfl : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  rw [Edge.ext h]

/-- Natural transformations between functors to a group are invertible. -/
instance {E : Type} [Category.{0} E] [Group G] {S T : E ⥤ SingleObj G} (α : S ⟶ T) : IsIso α :=
  have (x : E) : IsIso (α.app x) := IsIso.of_groupoid _
  NatIso.isIso_of_isIso_app α

end Group

end AdditionalLemmas
