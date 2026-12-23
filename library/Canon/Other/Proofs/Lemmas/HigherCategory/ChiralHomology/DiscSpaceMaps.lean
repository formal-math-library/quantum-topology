import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInMembers
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Maps of disc spaces between members

Discs over one parameter of a member are discs over a parameter of another whenever the first
fibre is contained in the second with the same framing. An open part of a tame member inside
another induces a weak equivalence of disc spaces as soon as, over one parameter, the inclusion of
fibres is deformed to an identity inside a tame member over a segment.

## Main definitions

* `Canon.FramedMember.FibreLE`: containment of framed fibres.
* `Canon.FramedMember.discSpaceMap`: the map of disc spaces of an open part.

## Main results

* `Canon.FramedMember.isWeakEquivalence_discSpaceMap`
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial

namespace Canon

variable {n l l' : ℕ} {a b c : SimplexCategory} {X : SegalGamma}

namespace FramedMember

/-- The fibre of `T` at `p` lies in that of `W` at `q`, with the same framing. -/
def FibreLE (T : FramedMember n a) (p : TopologicalSimplex a.len) (W : FramedMember n c)
    (q : TopologicalSimplex c.len) : Prop :=
  ∀ e (h : (e, p) ∈ T.carrier),
    ∃ h' : (e, q) ∈ W.carrier, W.framing.vec ⟨(e, q), h'⟩ = T.framing.vec ⟨(e, p), h⟩

theorem IsOpenPart.fibreLE {f : a ⟶ b} {T : FramedMember n a} {T' : FramedMember n b}
    (h : T.IsOpenPart f T') (p : TopologicalSimplex a.len) :
    T.FibreLE p T' (TopologicalSimplex.map f p) :=
  fun _ he ↦ ⟨h.mem he, (h.vec_eq he).symm⟩

end FramedMember

theorem DiscMap.LiesIn.of_fibreLE {d : DiscMap n l} {T : FramedMember n a} {W : FramedMember n c}
    {base : C(TopologicalSimplex l, TopologicalSimplex a.len)} (h : d.LiesIn T base)
    {base' : C(TopologicalSimplex l, TopologicalSimplex c.len)}
    (hle : ∀ s, T.FibreLE (base s) W (base' s)) : d.LiesIn W base' :=
  ⟨fun x s ↦ (hle s _ (h.mem x s)).fst, fun N x s e ↦ by
    obtain ⟨_, hv⟩ := hle s _ (h.mem x s)
    rw [h.2 N x s e, hv]⟩

namespace DiscsInMembers

variable {T : FramedMember n a} {W : FramedMember n c}

/-- Discs in a member moved to parameters of another member over which the fibres contain those
of the first. -/
def rebase (d : DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ T) X l)
    (base' : C(TopologicalSimplex l, TopologicalSimplex c.len))
    (hle : ∀ s, T.FibreLE (d.base s) W (base' s)) :
    DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ W) X l where
  map := d.map
  base := base'
  disc := d.disc
  inside i h j hj := (d.inside i h j hj).of_fibreLE hle
  disjoint := d.disjoint

end DiscsInMembers

namespace FramedMember

variable {T : FramedMember n a} {T' : FramedMember n b} {W : FramedMember n c}

/-- The map of disc spaces of an open part. -/
noncomputable def discSpaceMap {g : a ⟶ b} (h : T.IsOpenPart g T') (X : SegalGamma) :
    T.discSpace X ⟶ T'.discSpace X where
  app _ := ↾fun d ↦
    ⟨d.1.rebase ((TopologicalSimplex.map g).comp d.1.base) fun _ ↦ h.fibreLE _, d.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The map of the discs over one parameter given by a containment of fibres. -/
noncomputable def discsOverMap {p : TopologicalSimplex a.len} {q : TopologicalSimplex c.len}
    (hle : T.FibreLE p W q) (X : SegalGamma) :
    (T.discsOver X p : SSet) ⟶ (W.discsOver X q : SSet) where
  app L := ↾fun d ↦
    ⟨⟨d.1.1.rebase (ContinuousMap.const _ q) fun s ↦ by
      rw [show d.1.1.base = ContinuousMap.const _ p from d.2]
      exact hle, d.1.2⟩, rfl⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem isIso_discsOverMap {p : TopologicalSimplex a.len} {q : TopologicalSimplex c.len}
    (hle : T.FibreLE p W q) (hge : W.FibreLE q T p) (X : SegalGamma) :
    IsIso (discsOverMap hle X) :=
  ⟨discsOverMap hge X,
    NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ by
      refine Subtype.ext (Subtype.ext (DiscsInMembers.ext ?_ ?_ ?_))
      exacts [rfl, d.2.symm, fun _ _ _ ↦ rfl]),
    NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ by
      refine Subtype.ext (Subtype.ext (DiscsInMembers.ext ?_ ?_ ?_))
      exacts [rfl, d.2.symm, fun _ _ _ ↦ rfl])⟩

/-- The discs over one parameter swept along a segment over which the fibres contain theirs. -/
noncomputable def discsOverSweep {p : TopologicalSimplex a.len}
    (τ : C(TopologicalSimplex 1, TopologicalSimplex c.len))
    (hle : ∀ s, T.FibreLE p W (τ s)) (X : SegalGamma) :
    (T.discsOver X p : SSet) ⊗ Δ[1] ⟶ W.discSpace X where
  app L := ↾fun d ↦
    ⟨d.1.1.1.rebase
      (τ.comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv d.2))) fun s ↦ by
        rw [show d.1.1.1.base = ContinuousMap.const _ p from d.1.2]
        exact hle _, d.1.1.2⟩
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun d ↦ by
    refine Subtype.ext (DiscsInMembers.ext rfl ?_ fun _ _ _ ↦ rfl)
    change τ.comp (TopologicalSimplex.map (u.unop ≫ SSet.stdSimplex.objEquiv d.2)) =
      (τ.comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv d.2))).comp
        (TopologicalSimplex.map u.unop)
    rw [TopologicalSimplex.map_comp]
    rfl

/-- An open part of a tame member in another induces a weak equivalence of disc spaces, when
over one parameter the inclusion of the fibres is swept out in a tame member over a segment. -/
theorem isWeakEquivalence_discSpaceMap {g : a ⟶ b} (h : T.IsOpenPart g T') (hT : T.IsTame)
    (hT' : T'.IsTame) (hW : W.IsTame) (v : TopologicalSimplex a.len)
    (τ : C(TopologicalSimplex 1, TopologicalSimplex c.len))
    (h₀ : W.FibreLE (τ (stdSimplex.vertex 0)) T v)
    (h₁ : T'.FibreLE (TopologicalSimplex.map g v) W (τ (stdSimplex.vertex 1)))
    (h₁' : W.FibreLE (τ (stdSimplex.vertex 1)) T' (TopologicalSimplex.map g v))
    (hle : ∀ s, T.FibreLE v W (τ s)) (k : ℕ) :
    IsWeakEquivalence (discSpaceMap h (SegalGamma.mk k)) := by
  let X := SegalGamma.mk k
  let j₀ := discsOverMap (hle (stdSimplex.vertex 0)) X
  let r := discsOverMap (h.fibreLE v) X
  let j₁ := discsOverMap h₁ X
  have := isIso_discsOverMap (hle (stdSimplex.vertex 0)) h₀ X
  have := isIso_discsOverMap h₁ h₁' X
  have hA : IsWeakEquivalence (j₀ ≫ (W.discsOver X (τ (stdSimplex.vertex 0))).ι) :=
    (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso j₀)).2 (hW k _)
  have hvertex : ∀ (L : SimplexCategoryᵒᵖ) (i : Fin 2),
      τ.comp (TopologicalSimplex.map (SimplexCategory.const L.unop ⦋1⦌ i)) =
        ContinuousMap.const _ (τ (stdSimplex.vertex i)) := fun L i ↦
    ContinuousMap.ext fun s ↦ congrArg τ (by
      rw [show SimplexCategory.const L.unop ⦋1⦌ i =
        SimplexCategory.const L.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i from rfl,
        TopologicalSimplex.map_comp, ContinuousMap.comp_apply,
        show TopologicalSimplex.map (SimplexCategory.const L.unop ⦋0⦌ 0) s =
          stdSimplex.vertex 0 from (TopologicalSimplex.uniqueZero.eq_default _).trans
            (TopologicalSimplex.uniqueZero.eq_default _).symm]
      exact stdSimplex.map_vertex _ _)
  have hB : IsWeakEquivalence (r ≫ j₁ ≫ (W.discsOver X (τ (stdSimplex.vertex 1))).ι) := by
    refine hA.congr_isHomotopic (π₀_ihomVertex_eq (discsOverSweep τ hle X) ?_ ?_)
    · refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_)
      refine Subtype.ext (DiscsInMembers.ext ?_ ?_ ?_)
      exacts [rfl, hvertex L 0, fun _ _ _ ↦ rfl]
    · refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_)
      refine Subtype.ext (DiscsInMembers.ext ?_ ?_ ?_)
      exacts [rfl, hvertex L 1, fun _ _ _ ↦ rfl]
  have hr : IsWeakEquivalence r :=
    (IsWeakEquivalence.comp_iff_left
      ((IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso j₁)).2 (hW k _))).1 hB
  refine (IsWeakEquivalence.comp_iff_right (hT k v)).1 ?_
  have hsq : (T.discsOver X v).ι ≫ discSpaceMap h X =
      r ≫ (T'.discsOver X (TopologicalSimplex.map g v)).ι := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_)
    refine Subtype.ext (DiscsInMembers.ext ?_ ?_ ?_)
    exacts [rfl, (congrArg (TopologicalSimplex.map g).comp d.2).trans rfl, fun _ _ _ ↦ rfl]
  rw [hsq]
  exact hr.comp (hT' k _)

end FramedMember

end Canon
