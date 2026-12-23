import Canon.InfinityCat.CoherentNerve
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CoherentSliceArrows
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# The universal left fibration of spaces

The identity of the point is both strongly initial and strongly final among pointed spaces, and
the fibre of pointed spaces over a space has the points of that space for vertices and its
components for homotopy classes of edges from the point.

## Main results

* `StatementNotions.Yoneda.exists_zero_pointedSpaces`
* `StatementNotions.Yoneda.exists_bijective_points`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  SimplicialCategory InfinityCat InfinityFoundations

noncomputable section

namespace StatementNotions.Yoneda

/-- The identity of the point is strongly initial and strongly final among pointed spaces. -/
theorem exists_zero_pointedSpaces :
    ∃ z : (altSlice (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
        kanComplexNerve.{w})) _⦋0⦌,
      pointedSpacesProjection.app _ z = kanComplexNerve.point ∧ IsStronglyInitial z ∧
        IsStronglyFinal z := by
  have : SSet.Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  let pt := kanComplexNerve.point.{w}
  let X := altSliceUnder pt
  have hX : SSet.Quasicategory X := by
    have := (altSlice.leftFibrations_forget
      (SSet.const pt : Δ[0] ⟶ kanComplexNerve.{w})).innerFibration
    exact SSet.quasicategory_of_innerFibration (altSlice.forget _)
  have hid₀ : pointedSpacesProjection.app _ (altSliceUnder.id pt) = pt := by
    rw [altSliceUnder.id]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (altSliceUnder.mk_forget (x := pt) _ (comp_const _ _)) (op ⦋0⦌)) _).trans
        ((congrArg (fun f : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w} => f.app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0)) (comp_const ι₁ pt)).trans
            (InfinityCat.const_app_vertex _ _))
  refine ⟨altSliceUnder.id pt, hid₀, ?_, ?_⟩
  · obtain ⟨φ, h₀, h₁, hid, -⟩ := altSliceUnder.exists_contraction pt
    refine isStronglyInitial_of_contraction ((β_ Δ[1] X).hom ≫ φ) ?_ ?_ ?_
    · rw [← h₀]; rfl
    · rw [← h₁]; rfl
    · refine Eq.trans ?_ hid
      rfl
  · intro n σ hσ
    obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq σ
    let A : ((Δ[n + 1] : SSet.{w + 1}) ⊗ Δ[1]).Subcomplex :=
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{w + 1}).Subcomplex).prod ⊤
    let v₀ : (Δ[1] : SSet.{w + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    let Z₀ : ((Δ[n + 1] : SSet.{w + 1}) ⊗ Δ[1]).Subcomplex :=
      (⊤ : (Δ[n + 1] : SSet.{w + 1}).Subcomplex).prod
        (Subcomplex.range (SSet.const v₀ : (Δ[0] : SSet.{w + 1}) ⟶ Δ[1]))
    obtain ⟨f, hfA, hfZ⟩ := exists_glue A Z₀ (A ⊔ Z₀) le_rfl (prodTopProj _ ≫ G)
      (SSet.const pt) fun d z hA hZ ↦ by
        obtain ⟨k, hk⟩ := hZ.2
        refine Eq.trans ?_ (congrArg (fun f ↦ f.app d ⟨z.1, hA.1⟩) hG₀)
        refine congrArg (G.app d) (Prod.ext rfl ?_)
        exact hk.symm.trans (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)
    have hbd : ∀ b : (Δ[n + 1] : SSet.{w + 1}) _⦋0⦌,
        b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{w + 1}).Subcomplex).obj (op ⦋0⦌) := fun b ↦ by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      exact Set.mem_univ _
    have hA : ∀ b : ((Δ[n + 1] : SSet.{w + 1}) ⊗ Δ[1]) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) :=
      fun b ↦ ⟨hbd b.1, trivial⟩
    obtain ⟨F, hF⟩ := exists_extension_of_isStronglyFinal (A ⊔ Z₀) (fun b ↦ Or.inl (hA b)) f
      fun m b _ hb ↦ by
      have hb₁ : b.1 ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{w + 1}).Subcomplex).obj (op ⦋m + 1⦌) :=
        fun h ↦ hb (Or.inl ⟨h, trivial⟩)
      let c := (Δ[n + 1] : SSet.{w + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1
      have hc : (⟨c, hbd c⟩ : (∂Δ[n + 1] : SSet.{w + 1}) _⦋0⦌) =
          boundaryVertex n (Fin.last (n + 1)) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ last_of_notMem_boundary b.1 hb₁)
      have hlast : SSet.stdSimplex.asOrderHom b.2 (Fin.last (m + 1)) = 1 := by
        refine Fin.eq_one_of_ne_zero _ fun h0 ↦ hb (Or.inr ⟨trivial, ?_⟩)
        refine ⟨stdSimplex.const 0 0 _, SSet.stdSimplex.ext _ _ fun i ↦ ?_⟩
        exact (le_antisymm (((SSet.stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)).trans h0.le)
          (Fin.zero_le _)).symm
      let v := ((Δ[n + 1] : SSet.{w + 1}) ⊗ Δ[1]).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b
      have hv : f.app (op ⦋0⦌) ⟨v, Or.inl (hA v)⟩ = pt := by
        refine (hfA _ v _ (hA v)).trans ?_
        have h₁ : v.2 = (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{w + 1}) _⦋0⦌) :=
          SSet.stdSimplex.ext _ _ fun _ ↦ hlast
        change G.app (op ⦋0⦌) (⟨v.1, hbd v.1⟩, v.2) = pt
        refine (congrArg (G.app (op ⦋0⦌)) (Prod.ext hc h₁ : _ =
          ((boundaryVertex n (Fin.last (n + 1)), SSet.stdSimplex.obj₀Equiv.symm 1) :
            ((∂Δ[n + 1] : SSet.{w + 1}) ⊗ Δ[1]) _⦋0⦌))).trans ?_
        have hG₁ := congrArg
          (fun f ↦ f.app (op ⦋0⦌) (boundaryVertex n (Fin.last (n + 1))))
          (altSliceUnder.mk_forget G hG₀)
        rw [hG] at hG₁
        refine Eq.trans ?_ (hG₁.symm.trans ((congrArg (pointedSpacesProjection.app _) hσ).trans
          hid₀))
        exact congrArg (G.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))
      exact hv ▸ (isStronglyFinal_iff_isHomTerminal _).2 SSet.isHomTerminal_pt.{w}
    have h₀ : ι₀ ≫ F = SSet.const pt := by
      ext d z
      have hm : ((z, SSet.stdSimplex.const 1 0 d) :
          ((Δ[n + 1] : SSet.{w + 1}) ⊗ Δ[1]).obj d) ∈ Z₀.obj d :=
        ⟨trivial, SSet.stdSimplex.const 0 0 d, SSet.stdSimplex.ext _ _ fun _ ↦ rfl⟩
      refine Eq.trans ?_ ((congrArg (fun f ↦ f.app d ⟨_, Or.inr hm⟩) hF).trans
        (hfZ d _ (Or.inr hm) hm))
      exact congrArg (F.app d) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))
    refine ⟨altSliceUnder.mk F h₀, ?_⟩
    rw [altSliceUnder.comp_mk, ← hG]
    congr 1
    ext d z
    exact (congrArg (fun f ↦ f.app d ⟨(z.1.1, z.2), Or.inl ⟨z.1.2, trivial⟩⟩) hF).trans
      (hfA d _ _ ⟨z.1.2, trivial⟩)

/-- Two maps of spaces are homotopic edges exactly when an edge joins them in the space of maps. -/
theorem homMk_morphismEdge_eq_iff {K X : SSet.Kan.{w}} (f g : K ⟶ X) :
    Truncated.HomotopyCategory.homMk (CoherentNerve.morphismEdge f).toTruncated =
        Truncated.HomotopyCategory.homMk (CoherentNerve.morphismEdge g).toTruncated ↔
      ∃ e : (sHom K X) _⦋1⦌,
        (sHom K X).δ 1 e = homEquiv' K X g ∧ (sHom K X).δ 0 e = homEquiv' K X f := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have hi : CoherentNerve.morphismEdge (𝟙 X) = SSet.Edge.id (CoherentNerve.vertexOf X) := by
    refine (congrArg (·.map (CoherentNerve.ofNerve SSet.Kan.{w})) (nerve.edgeMk_id X)).trans ?_
    exact SSet.Edge.map_id _ _
  rw [← CoherentNerve.exists_two_simplex_iff g f]
  refine (Iff.trans ?_ (TwoCells.nonempty_compStruct_iff (CoherentNerve.morphismEdge f)
    (CoherentNerve.morphismEdge (𝟙 X)) (CoherentNerve.morphismEdge g)).symm).trans ⟨?_, ?_⟩
  · have h₁ :
        Truncated.HomotopyCategory.homMk (CoherentNerve.morphismEdge (𝟙 X)).toTruncated = 𝟙 _ := by
      rw [hi]; exact Truncated.HomotopyCategory.homMk_id _
    exact ⟨fun h => ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)).trans h, fun h =>
      ((congrArg (Truncated.HomotopyCategory.homMk (CoherentNerve.morphismEdge f).toTruncated ≫ ·)
        h₁).trans (Category.comp_id _)).symm.trans h⟩
  · rintro ⟨s⟩
    exact ⟨s.simplex, s.d₀, s.d₁, s.d₂⟩
  · rintro ⟨S, h₀, h₁, h₂⟩
    exact ⟨SSet.Edge.CompStruct.mk S h₂ h₀ h₁⟩

/-- Out of a one-point simplicial set the edges of maps are the edges of the target. -/
theorem exists_sHom_edge_iff {K X : SSet.{w}} (hK : ∀ d, Unique (K.obj d)) (k : K _⦋0⦌)
    (f g : K ⟶ X) :
    (∃ e : (sHom K X) _⦋1⦌, (sHom K X).δ 1 e = homEquiv' K X g ∧
        (sHom K X).δ 0 e = homEquiv' K X f) ↔
      Nonempty (SSet.Edge (g.app _ k) (f.app _ k)) := by
  have hv : ∀ h : K ⟶ X, homEquiv' K X h = TwoCells.funSimplex (fst K Δ[0] ≫ h) := fun h => by
    apply Functor.functorHom_ext
    intro d a
    rfl
  have hs : ∀ (i : Fin 2) (h : K ⊗ Δ[1] ⟶ X) (r : K ⟶ X),
      (sHom K X).δ i (TwoCells.funSimplex h) = homEquiv' K X r ↔
        X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = r.app _ k := fun i h r => by
    rw [hv, TwoCells.δ_funSimplex]
    refine ⟨fun e => ?_, fun e => congrArg TwoCells.funSimplex ?_⟩
    · replace e := TwoCells.funSimplex_injective e
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, Category.comp_id,
        SSet.comp_const]
      have : lift (SSet.const k) (stdSimplex.δ i) =
          lift (SSet.const k) (𝟙 Δ[0]) ≫ (K ◁ stdSimplex.δ i) := by
        rw [lift_whiskerLeft, Category.id_comp]
      rw [this, Category.assoc, e, lift_fst_assoc]
      change SSet.yonedaEquiv (SSet.const k ≫ r) = _
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
    · have hcancel : ∀ {n : ℕ}, snd K Δ[n] ≫ lift (SSet.const k) (𝟙 Δ[n]) = 𝟙 (K ⊗ Δ[n]) :=
        fun {n} => CartesianMonoidalCategory.hom_ext _ _
          (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
            @Subsingleton.elim _ (hK d).instSubsingleton _ _)) (by simp)
      rw [← Category.id_comp ((K ◁ stdSimplex.δ i) ≫ h), ← Category.id_comp (fst K Δ[0] ≫ r),
        ← hcancel]
      simp only [Category.assoc]
      congr 1
      refine SSet.yonedaEquiv.injective ?_
      rw [lift_whiskerLeft_assoc, Category.id_comp, lift_fst_assoc, SSet.const_comp,
        SSet.yonedaEquiv_const, ← e, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift,
        Category.comp_id, SSet.comp_const]
  constructor
  · rintro ⟨e, h₁, h₀⟩
    obtain ⟨h, rfl⟩ := TwoCells.exists_funSimplex_eq e
    exact ⟨SSet.Edge.mk _ ((hs 1 h g).1 h₁) ((hs 0 h f).1 h₀)⟩
  · rintro ⟨ε⟩
    have hε : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ snd K Δ[1] ≫
        SSet.yonedaEquiv.symm ε.edge) = ε.edge := by
      rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact ⟨TwoCells.funSimplex (snd K Δ[1] ≫ SSet.yonedaEquiv.symm ε.edge),
      (hs 1 _ g).2 ((congrArg (X.δ 1) hε).trans ε.src_eq),
      (hs 0 _ f).2 ((congrArg (X.δ 0) hε).trans ε.tgt_eq)⟩

/-- The vertices of pointed spaces over a space correspond to its points, and their edges from
the point are homotopic exactly when the points are joined by an edge: so the components of the
fibre over a space are those of the space. -/
theorem exists_bijective_points (x : kanComplexNerve.{w} _⦋0⦌) :
    ∃ F : (x.obj ⟨⟨0⟩⟩).obj _⦋0⦌ → { s // pointedSpacesProjection.{w}.app (op ⦋0⦌) s = x },
      Function.Bijective F ∧ ∀ (p q : (x.obj ⟨⟨0⟩⟩).obj _⦋0⦌)
        (es et : SSet.Edge kanComplexNerve.point x),
        es.edge = SSet.yonedaEquiv (lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ (F p).1.1.1) →
        et.edge = SSet.yonedaEquiv (lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ (F q).1.1.1) →
        (Truncated.HomotopyCategory.homMk es.toTruncated =
            Truncated.HomotopyCategory.homMk et.toTruncated ↔ Nonempty (SSet.Edge p q)) := by
  obtain ⟨X, rfl⟩ : ∃ X : SSet.Kan.{w}, x = CoherentNerve.vertexOf X :=
    ⟨_, KanNerveConstColimit.eq_vertexOf x⟩
  let P : SSet.Kan.{w} := kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩
  let hom (p : X.obj _⦋0⦌) : P ⟶ X := ObjectProperty.homMk (SSet.yonedaEquiv.symm p)
  refine ⟨fun p => ⟨CoherentNerve.sliceVertex (hom p), CoherentNerve.forget_sliceVertex _⟩,
    ⟨fun p q h => ?_, fun ⟨s, hs⟩ => ?_⟩, fun p q es et hes het => ?_⟩
  · exact SSet.yonedaEquiv.symm.injective
      (congrArg (·.hom) (CoherentNerve.sliceVertex_injective (congrArg Subtype.val h)))
  · obtain ⟨W, g, hg⟩ := CoherentNerve.exists_sliceVertex_eq (C := SSet.Kan.{w}) (s := P) s
    obtain rfl : W = X := congrArg (fun c : kanComplexNerve.{w} _⦋0⦌ => c.obj ⟨⟨0⟩⟩)
      (((CoherentNerve.forget_sliceVertex g).symm.trans
        ((congrArg (pointedSpacesProjection.app _) hg).symm.trans hs)) :
          CoherentNerve.vertexOf W = CoherentNerve.vertexOf X)
    refine ⟨SSet.yonedaEquiv g.hom, Subtype.ext ?_⟩
    refine Eq.trans ?_ hg.symm
    exact congrArg CoherentNerve.sliceVertex
      (ObjectProperty.hom_ext _ (Equiv.symm_apply_apply _ _))
  · obtain rfl : es = CoherentNerve.morphismEdge (hom p) :=
      SSet.Edge.ext (hes.trans (Equiv.apply_symm_apply _ _))
    obtain rfl : et = CoherentNerve.morphismEdge (hom q) :=
      SSet.Edge.ext (het.trans (Equiv.apply_symm_apply _ _))
    refine eq_comm.trans ((homMk_morphismEdge_eq_iff (hom q) (hom p)).trans ?_)
    let hP : ∀ d, Unique (P.obj.obj d) := fun d =>
      { default := SSet.stdSimplex.const 0 0 d
        uniq := fun _ => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _ }
    refine (exists_sHom_edge_iff hP (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{w}) _⦋0⦌)
      (hom q).hom (hom p).hom).trans ?_
    have hv : ∀ r : X.obj _⦋0⦌,
        (SSet.yonedaEquiv.symm r).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = r := fun r => by
      refine Eq.trans (congrArg ((SSet.yonedaEquiv.symm r).app (op ⦋0⦌))
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _ :
          _ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ?_
      exact Equiv.apply_symm_apply SSet.yonedaEquiv r
    rw [show (hom p).hom.app _ _ = p from hv p, show (hom q).hom.app _ _ = q from hv q]
    exact Iff.rfl

end StatementNotions.Yoneda
