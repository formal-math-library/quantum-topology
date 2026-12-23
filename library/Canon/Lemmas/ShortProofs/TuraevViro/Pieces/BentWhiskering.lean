/-
Bending commutes with whiskering out of the empty manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Bordism.TwoSumHGluing
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendTwo
import Canon.Lemmas.Bordism.SeamReplace
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc

/-!
# Bent whiskerings

For bordisms out of the empty manifold the class of a bent whiskered cobordism is the horizontal
composite of the bent class and of the identity of the second bordism next to the empty one.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isHorizontalGluing_bendTwo`: bending a horizontal gluing
  with a cylinder.
* `ShortProofs.TuraevViroExtended.Pieces.mk_bendTwo_hcomp_id`: the class of the bent gluing.
* `ShortProofs.TuraevViroExtended.Pieces.mk_bendTwo_hcomp_of_isEmpty`: **the class of a bent
  whiskering** over a seam with a cylinder, in the gluings of the bent bordisms.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open BordismB ShortProofs.TuraevViro
open TwoBordism (Class)

variable {m : ℕ} {M N L : ClosedOrientedManifold m} [IsEmpty M.carrier] {S T : BordismB M N}
  {A B : BordismB M L} {l : BordismB N L} {R : BordismB M.reverse M.reverse} [IsEmpty R.carrier]
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : l.carrier → B.carrier} {a : (l.sum R).carrier → A.bendIn.carrier}
  {b : (l.sum R).carrier → B.bendIn.carrier}

/-- **Bending a horizontal gluing with a cylinder**, when the incoming end is empty. -/
theorem isHorizontalGluing_bendTwo {W : TwoBordism S T} {X : TwoBordism A B}
    {j : W.carrier → X.carrier} {j' : (TwoBordism.cylinder l).carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j')
    (hA : IsGluing S.bendIn (l.sum R) A.bendIn a₁ a)
    (hB : IsGluing T.bendIn (l.sum R) B.bendIn b₁ b) (ha : a ∘ Sum.inl = a₂)
    (hb : b ∘ Sum.inl = b₂) :
    ∃ j'', TwoBordism.IsHorizontalGluing (bendTwo W) (TwoBordism.cylinder (l.sum R)) (bendTwo X)
      a₁ a b₁ b j j'' := by
  obtain ⟨-, -, hs, -, ⟨εo, hεo, hout⟩, ⟨εs, hεs, hsrc⟩, εt, hεt, htgt⟩ := h
  have : IsEmpty (BordismB.cylinder M.reverse).carrier :=
    ⟨fun w => isEmptyElim (α := M.carrier) (cylinderDiffeomorph M.reverse w).2⟩
  let e := (cylinderSumDiffeomorph N M.reverse).trans
    (Diffeomorph.sumEmpty (𝓡∂ (m + 1)) (BordismB.cylinder N).carrier ∞
      (M' := (BordismB.cylinder M.reverse).carrier))
  let e' := (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr
    (Diffeomorph.sumEmpty (𝓡∂ (m + 1)) l.carrier ∞ (M' := R.carrier))
  have he' : (TwoBordism.cylinder (l.sum R)).orientation.Preserves
      (TwoBordism.cylinder l).orientation e' :=
    (Manifold.Orientation.Preserves.id _).prodMap
      (Manifold.Orientation.preserves_sumEmpty l.orientation R.orientation)
      mdifferentiable_id ((Diffeomorph.sumEmpty (𝓡∂ (m + 1)) l.carrier ∞
        (M' := R.carrier)).mdifferentiable (by simp))
  have hc₁ : W.outCollar ∘ Prod.map id e = bendSide W := by
    funext ⟨t, y⟩
    obtain ⟨z, rfl⟩ := (cylinderSumDiffeomorph N M.reverse).symm.surjective y
    rcases z with z | z
    · simp [e, bendSide]; rfl
    · exact isEmptyElim z
  have hc₂ : ∀ p, e' ((TwoBordism.cylinder (l.sum R)).inCollar p) =
      ((TwoBordism.cylinder l).inCollar ∘ Prod.map id e) p := by
    rintro ⟨t, y⟩
    obtain ⟨⟨u, z⟩, rfl⟩ := (cylinderDiffeomorph (N.sum M.reverse)).symm.surjective y
    rcases z with z | z
    · rfl
    · exact isEmptyElim (α := M.carrier) z
  refine ⟨j' ∘ e', hA, hB, ?_,
    ⟨1, one_pos, fun p => isEmptyElim (cylinderDiffeomorph _ p.2).2⟩,
    ⟨εo, hεo, ?_⟩, ⟨εs, hεs, fun t ht => ⟨(hsrc t ht).1, ?_⟩⟩,
    εt, hεt, fun t ht => ⟨(htgt t ht).1, ?_⟩⟩
  · have key := (hs.comp_diffeomorph e).comp_diffeomorph_right e' he' hc₂
    rw [hc₁] at key
    exact key
  · rintro ⟨t, y⟩ hp
    obtain ⟨⟨u, z⟩, rfl⟩ := (cylinderDiffeomorph (L.sum M.reverse)).symm.surjective y
    rcases z with z | z
    · exact hout (t, (cylinderDiffeomorph L).symm (u, z)) hp
    · exact isEmptyElim (α := M.carrier) z
  · rintro (w | w)
    · exact ((hsrc t ht).2 w).trans
        (congrArg (fun q => X.sourceCollar (t, q)) (congrFun ha w).symm)
    · exact isEmptyElim w
  · rintro (w | w)
    · exact ((htgt t ht).2 w).trans
        (congrArg (fun q => X.targetCollar (t, q)) (congrFun hb w).symm)
    · exact isEmptyElim w

/-- The bent composite with an identity is the composite of the bent class with an identity. -/
theorem mk_bendTwo_hcomp_id (hX : IsGluing S l A a₁ a₂) (hX' : IsGluing T l B b₁ b₂)
    (hA : IsGluing S.bendIn (l.sum R) A.bendIn a₁ a)
    (hB : IsGluing T.bendIn (l.sum R) B.bendIn b₁ b) (ha : a ∘ Sum.inl = a₂)
    (hb : b ∘ Sum.inl = b₂) {W : TwoBordism S T} {X : TwoBordism A B}
    (hX₂ : Class.mk X = Class.hcomp hX hX' (Class.mk W) (Class.id l)) :
    Class.mk (bendTwo X) =
      Class.hcomp hA hB (Class.mk (bendTwo W)) (Class.id (l.sum R)) := by
  obtain ⟨W₁, W₂, X₁, j, j', hW₁, hW₂, hX₁, hG⟩ :=
    Class.isHComp_hcomp hX hX' (Class.mk W) (Class.id l)
  obtain ⟨i, i', hG'⟩ := hG.exists_of_equiv (Class.mk_eq_mk_iff.1 hW₁.symm)
    (Class.mk_eq_mk_iff.1 hW₂.symm : (TwoBordism.cylinder l).Equiv W₂)
  obtain ⟨i'', hG''⟩ := isHorizontalGluing_bendTwo hG' hA hB ha hb
  exact (Class.mk_eq_mk_iff.2 (equiv_bendTwo (Class.mk_eq_mk_iff.1 (hX₂.trans hX₁.symm)))).trans
    (Class.IsHComp.eq_hcomp ⟨_, _, _, _, _, rfl, rfl, rfl, hG''⟩ hA hB)

/-- **The class of a bent whiskering** over a seam with a cylinder, out of the empty manifold. -/
theorem mk_bendTwo_hcomp_of_isEmpty {f f' y y' : BordismB M N} {g : BordismB N L}
    {X X' : BordismB M L} {i₁ : f.carrier → y.carrier}
    {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → X.carrier}
    {j₂ : g.carrier → X.carrier} {i₁' : f'.carrier → y'.carrier}
    {i₂' : (BordismB.cylinder N).carrier → y'.carrier} {j₁' : y'.carrier → X'.carrier}
    {j₂' : g.carrier → X'.carrier} (h₁ : IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (h₂ : IsGluing y g X j₁ j₂) (h₁' : IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
    (h₂' : IsGluing y' g X' j₁' j₂')
    {a₂ : ((glue (BordismB.cylinder N) g).sum (BordismB.cylinder M).mate).carrier →
      X.bendIn.carrier}
    {b₂ : ((glue (BordismB.cylinder N) g).sum (BordismB.cylinder M).mate).carrier →
      X'.bendIn.carrier}
    (hA : IsGluing f.bendIn ((glue (BordismB.cylinder N) g).sum (BordismB.cylinder M).mate)
      X.bendIn (j₁ ∘ i₁) a₂)
    (hA' : IsGluing f'.bendIn ((glue (BordismB.cylinder N) g).sum (BordismB.cylinder M).mate)
      X'.bendIn (j₁' ∘ i₁') b₂)
    (hQ : j₂ = a₂ ∘ Sum.inl ∘ glueR (BordismB.cylinder N) g)
    (hT : j₁ ∘ i₂ = a₂ ∘ Sum.inl ∘ glueL (BordismB.cylinder N) g)
    (hQ' : j₂' = b₂ ∘ Sum.inl ∘ glueR (BordismB.cylinder N) g)
    (hT' : j₁' ∘ i₂' = b₂ ∘ Sum.inl ∘ glueL (BordismB.cylinder N) g)
    {W : TwoBordism f f'} {Z : TwoBordism X X'}
    (hZ : Class.mk Z = Class.hcomp h₂ h₂'
      (Class.hcomp h₁ h₁' (Class.mk W) (Class.id (BordismB.cylinder N))) (Class.id g)) :
    Class.mk (bendTwo Z) = Class.hcomp hA hA' (Class.mk (bendTwo W))
      (Class.id ((glue (BordismB.cylinder N) g).sum (BordismB.cylinder M).mate)) := by
  have hz := isGluing_glueL_glueR (BordismB.cylinder N) g
  have : IsEmpty (BordismB.cylinder M).mate.carrier :=
    ⟨fun w => isEmptyElim (α := M.carrier) (cylinderDiffeomorph M w).2⟩
  refine mk_bendTwo_hcomp_id (h₁.assoc hz h₂) (h₁'.assoc hz h₂') hA hA' ?_ ?_
    (hZ.trans ((Class.hcomp_assoc h₁ h₁' hz hz h₂ h₂' _ _ _).trans
      (congrArg (Class.hcomp (h₁.assoc hz h₂) (h₁'.assoc hz h₂') (Class.mk W))
        (Class.hcomp_id_id hz))))
  · funext w
    rcases hz.exists_eq w with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact (congrFun hT v).symm.trans (hz.desc_left _ _ v).symm
    · exact (congrFun hQ v).symm.trans (hz.desc_right (IsGluing.assoc_compat h₁ h₂) v).symm
  · funext w
    rcases hz.exists_eq w with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact (congrFun hT' v).symm.trans (hz.desc_left _ _ v).symm
    · exact (congrFun hQ' v).symm.trans (hz.desc_right (IsGluing.assoc_compat h₁' h₂') v).symm

end ShortProofs.TuraevViroExtended.Pieces

end
