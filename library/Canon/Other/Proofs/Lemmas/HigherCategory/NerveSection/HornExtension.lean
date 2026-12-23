import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Extending families of sections along horns

A family of sections of a diagram of quasicategories on the union of `X × Λ^{n+1}_i` and
`A × Δ^{n+1}`, carrying the edges at vertices of `X` to equivalences, extends to a family on
`X × Δ^{n+1}`: first at the vertices, then simplex by simplex, by relative horns in quasicategories.

## Main results

* `Canon.NerveSection.exists_extension_horn`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

/-- A map into a quasicategory on a relative horn of small simplices, carrying vertical edges to
equivalences, extends to such a map. -/
theorem exists_extension_horn_cell {S : SSet.{u}} [SSet.Quasicategory S] {m n : ℕ}
    (i : Fin (n + 2))
    (f : SSet.uliftFunctor.{u, 0}.obj
      ((∂Δ[m].unionProd Λ[n + 1, i] : ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})).Subcomplex) :
        SSet.{0}) ⟶ S)
    (hf : ∀ (b : (Δ[m] : SSet.{0}) _⦋0⦌) (e : (Δ[n + 1] : SSet.{0}) _⦋1⦌)
      (h : ((Δ[m] : SSet.{0}).σ 0 b, e) ∈
        (∂Δ[m].unionProd Λ[n + 1, i] : ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})).Subcomplex).obj
          _),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (f.app _ ⟨⟨_, h⟩⟩))) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})) ⟶ S,
      SSet.uliftFunctor.{u, 0}.map
        (∂Δ[m].unionProd Λ[n + 1, i] :
          ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})).Subcomplex).ι ≫ g = f ∧
      ∀ b e, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (g.app (op ⦋1⦌)
        ⟨((Δ[m] : SSet.{0}).σ 0 b, e)⟩)) := by
  let D := (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let S₀ : ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})).Subcomplex := ∂Δ[m].unionProd Λ[n + 1, i]
  let low : ∀ {k : SimplexCategoryᵒᵖ}, (D : SSet.{u}).obj k →
      (SSet.uliftFunctor.{u, 0}.obj (S₀ : SSet.{0})).obj k := fun z ↦
    ⟨⟨(SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.1.1),
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.1.2)),
      z.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩⟩⟩
  let f' : (D : SSet.{u}) ⟶ S :=
    { app := fun k ↦ ↾fun z ↦ f.app k (low z)
      naturality := fun k k' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        NatTrans.naturality_apply f g (low z) }
  obtain ⟨G, hG, hG'⟩ := SSet.exists_extension_horn SSet.hasEquivalenceHornFillers
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) i f' fun b e h ↦ hf
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv b))
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e))
      (h.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩)
  let up : ∀ {k : SimplexCategoryᵒᵖ}, ((Δ[m] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})).obj k →
      ((Δ[m] : SSet.{u}) ⊗ (Δ[n + 1] : SSet.{u})).obj k := fun z ↦
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.1),
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv z.2))
  refine ⟨{ app := fun k ↦ ↾fun z ↦ G.app k (up z.down)
            naturality := fun k k' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
              NatTrans.naturality_apply G g (up z.down) }, ?_, fun b e ↦ ?_⟩
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨z⟩ ↦ ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hG k)
      (⟨up z.1, z.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩⟩ :
        (D : SSet.{u}).obj k)
  · exact hG' (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv b))
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e))

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}} {n : ℕ}
  {i : Fin (n + 2)} {A : X.Subcomplex}

/-- The extensions of a family on a relative horn, at the vertices of the base or with all of them
in the part already given. -/
theorem exists_extension_horn_of_vertices (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (s : NerveSection ((A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex)).ι ≫
      fst X (Δ[n + 1] : SSet.{0}) ≫ p) F)
    (hs : ∀ z : (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet) _⦋1⦌,
      (∃ a, z.1.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app z)))
    (hA : ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → x ∉ A.obj _ →
      m = 0 ∨ ∀ a : X _⦋0⦌, a ∈ A.obj _) :
    ∃ t : NerveSection (fst X (Δ[n + 1] : SSet.{0}) ≫ p) F,
      (∀ {k} (z : (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet).obj k),
        t.app z.1 = s.app z) ∧
      ∀ e : (X ⊗ (Δ[n + 1] : SSet.{0})) _⦋1⦌,
        (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)) := by
  obtain ⟨t, ht, hQ⟩ := exists_extension_cells_of_map s
    (fun {m} _ g ↦ ∀ b e, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (g.app (op ⦋1⦌)
      ⟨((Δ[m] : SSet.{0}).σ 0 b, e)⟩)))
    fun m x hx hxA f hf ↦ by
      have := hF (chain p x).right
      refine exists_extension_horn_cell i f fun b e h ↦ ?_
      have hmem : (cellHom (Δ[n + 1] : SSet.{0}) x).app (op ⦋1⦌)
          ((Δ[m] : SSet.{0}).σ 0 b, e) ∈
            (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex)).obj (op ⦋1⦌) := by
        rcases h with h | h
        · exact Or.inl ⟨trivial, h.2⟩
        · rcases hA m x hx hxA with rfl | ha
          · rw [SSet.boundary_zero] at h
            exact h.1.elim
          · refine Or.inr ⟨?_, trivial⟩
            refine Set.mem_of_eq_of_mem ?_ (A.map (SimplexCategory.σ (n := 0) 0).op
              (ha ((SSet.yonedaEquiv.symm x).app _ b)))
            exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm x)
              (SimplexCategory.σ (n := 0) 0).op b
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (hf ⟨_, h⟩ hmem).symm ?_
      refine SSet.isEquivalenceEdge_mk'_app (hs ⟨_, hmem⟩ ⟨(SSet.yonedaEquiv.symm x).app _ b, ?_⟩) _
      refine (NatTrans.naturality_apply (SSet.yonedaEquiv.symm x) _ b).trans ?_
      exact congrArg (fun g ↦ X.map g ((SSet.yonedaEquiv.symm x).app _ b))
        (congrArg Quiver.Hom.op (Subsingleton.elim (SimplexCategory.σ (n := 0) 0) _))
  refine ⟨t, ht, fun e ⟨a, ha⟩ ↦ ?_⟩
  by_cases hA' : a ∈ A.obj _
  · have hz : e ∈ (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex)).obj _ :=
      Or.inr ⟨Set.mem_of_eq_of_mem ha (A.map _ hA'), trivial⟩
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (ht ⟨e, hz⟩).symm
      (hs ⟨e, hz⟩ ⟨a, ha⟩)
  · have h := hQ 0 a (by simp) hA' (SSet.stdSimplex.obj₀Equiv.symm 0) e.2
    have hy : (cellHom (Δ[n + 1] : SSet.{0}) a).app (op ⦋1⦌)
        ((Δ[0] : SSet.{0}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0), e.2) = e := by
      refine Prod.ext ?_ rfl
      rw [ha]
      refine (NatTrans.naturality_apply (SSet.yonedaEquiv.symm a) _ _).trans ?_
      refine (congrArg (X.map _) (?_ : (SSet.yonedaEquiv.symm a).app _ _ = a)).trans
        (congrArg (fun g ↦ X.map g a) (congrArg Quiver.Hom.op (Subsingleton.elim _ _)))
      change X.map _ a = a
      exact (congrArg (fun g ↦ X.map g a) (congrArg Quiver.Hom.op
        (Subsingleton.elim _ (𝟙 ⦋0⦌)))).trans (X.map_id_apply _ a)
    have key : ∀ (y : (X ⊗ (Δ[n + 1] : SSet.{0})) _⦋1⦌), y = e →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app y)) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)) := by
      rintro y rfl hy
      exact hy
    refine key _ hy ?_
    obtain ⟨h', hh⟩ := cellArrow_eq_eqToHom (p := p) a
      (((Δ[0] : SSet.{0}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0), e.2) :
        ((Δ[0] : SSet.{0}) ⊗ (Δ[n + 1] : SSet.{0})) _⦋1⦌)
      fun j ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    refine SSet.isEquivalenceEdge_of_map_eqToHom h' _ ?_
    rw [← hh]
    exact h

/-- A family of sections of a diagram of quasicategories on the union of the product with a horn
and that of a part of the base with the simplex extends to a family on the whole product. -/
theorem exists_extension_horn (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (s : NerveSection ((A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex)).ι ≫
      fst X (Δ[n + 1] : SSet.{0}) ≫ p) F)
    (hs : ∀ z : (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet) _⦋1⦌,
      (∃ a, z.1.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app z))) :
    ∃ t : NerveSection (fst X (Δ[n + 1] : SSet.{0}) ≫ p) F,
      (∀ {k} (z : (A.unionProd (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet).obj k),
        t.app z.1 = s.app z) ∧
      ∀ e : (X ⊗ (Δ[n + 1] : SSet.{0})) _⦋1⦌,
        (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)) := by
  let B : X.Subcomplex := A ⊔ X.skeleton 1
  let Λ : (Δ[n + 1] : SSet.{0}).Subcomplex := Λ[n + 1, i]
  let φ : ((A.preimage B.ι).unionProd Λ : SSet) ⟶ (A.unionProd Λ : SSet) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ B.ι ▷ _) (by
      rintro k _ ⟨z, rfl⟩
      exact z.2.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩) fun h ↦ Or.inr ⟨h.1, trivial⟩)
  obtain ⟨t₁, ht₁, hv₁⟩ := exists_extension_horn_of_vertices (p := B.ι ≫ p) (A := A.preimage B.ι)
    hF (s.pullback φ)
    (fun z ⟨a, ha⟩ ↦ hs (φ.app _ z) ⟨a.1, congrArg Subtype.val ha⟩)
    fun m x hx hxA ↦ Or.inl (by
      have hx' := (SSet.Subcomplex.mem_nonDegenerate_iff B x).1 hx
      rcases x.2 with h | h
      · exact (hxA h).elim
      · have := (SSet.mem_skeleton_obj_iff_of_nonDegenerate _ ⟨x.1, hx'⟩ 1).1 h
        omega)
  obtain ⟨s₂, hu₂, hv₂', -⟩ := exists_section_unionProd (φ := B.ι)
    (u := s.pullback (SSet.Subcomplex.lift (X ◁ Λ.ι) (by
      rintro k _ ⟨z, rfl⟩
      exact Or.inl ⟨trivial, z.2.2⟩)))
    (v := t₁) fun {k} x b ↦ by
      exact (ht₁ ⟨(x, b.1), Or.inl ⟨trivial, b.2⟩⟩).symm
  have hr : SSet.Subcomplex.range B.ι = B := Subfunctor.range_ι B
  have hv : ∀ a : X _⦋0⦌, a ∈ (SSet.Subcomplex.range B.ι).obj _ := fun a ↦
    Set.mem_of_eq_of_mem rfl (hr.symm ▸ Or.inr (SSet.mem_skeleton _ _ Nat.one_pos))
  have val : ∀ {k} (z : (((SSet.Subcomplex.range B.ι).unionProd Λ) : SSet).obj k),
      (∀ (h : z.1.2 ∈ Λ.obj k), s₂.app z = s.app ⟨z.1, Or.inl ⟨trivial, h⟩⟩) ∧
      ∀ (h : z.1.1 ∈ B.obj k), s₂.app z = t₁.app ((⟨z.1.1, h⟩, z.1.2) :
        ((B : SSet) ⊗ (Δ[n + 1] : SSet.{0})).obj k) := by
    intro k z
    refine ⟨fun h ↦ hu₂ ((z.1.1, ⟨z.1.2, h⟩) : (X ⊗ (Λ : SSet.{0})).obj k), fun h ↦ ?_⟩
    exact hv₂' ((⟨z.1.1, h⟩, z.1.2) : ((B : SSet) ⊗ (Δ[n + 1] : SSet.{0})).obj k)
  obtain ⟨t, ht, hv₂⟩ := exists_extension_horn_of_vertices
    (A := SSet.Subcomplex.range B.ι) hF s₂
    (fun z ⟨a, ha⟩ ↦ by
      have hB : z.1.1 ∈ B.obj _ :=
        Set.mem_of_eq_of_mem ha (hr ▸ (SSet.Subcomplex.range B.ι).map _ (hv a))
      rw [(val z).2 hB]
      exact hv₁ _ ⟨⟨a, hr ▸ hv a⟩, Subtype.ext ha⟩)
    fun m x _ _ ↦ Or.inr hv
  refine ⟨t, fun {k} z ↦ ?_, hv₂⟩
  rcases z.2 with h | h
  · exact (ht ⟨z.1, Or.inl h⟩).trans ((val ⟨z.1, Or.inl h⟩).1 h.2)
  · have hB : z.1.1 ∈ B.obj k := Or.inl h.1
    refine (ht ⟨z.1, Or.inr ⟨hr.symm ▸ hB, trivial⟩⟩).trans (((val ⟨z.1, _⟩).2 hB).trans ?_)
    exact ht₁ ⟨(⟨z.1.1, hB⟩, z.1.2), Or.inr ⟨h.1, trivial⟩⟩

end Canon.NerveSection
