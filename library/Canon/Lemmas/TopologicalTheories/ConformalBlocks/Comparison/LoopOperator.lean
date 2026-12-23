/-
The operator of a loop frame on the surface of its two cuts.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.LoopPush

/-!
# Loop operators

A loop frame makes an operator on the space of the surface of its two cuts: a pair of dual labels
is created at the unit point, pushed round the second cut and annihilated.  The transported maps
of both cuts carry it to one operator, and on a component of the second cut it is a scalar of the
label, which `SeparatesLabels` makes different for different labels.

## Main results

* `FarTopology.ConformalBlocks.LoopFrame.exists_operator`: the operator.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}
  {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}

/-- The component of a label along a cut beside another surface. -/
theorem SumCut.unionIso_component {Y T : MarkedSurface} {D : SurfaceCut Y} (Q : SumCut D T)
    {l : Y.points → Λ} {m : T.points → Λ}
    {lX : (D.target.union T).points → Λ}
    (g : Labeled.mk (Y.union T) (sumLabels l m) ⟶ Labeled.mk (D.target.union T) lX)
    (hg : g.toMorphism = ⟨Quot.mk _ (D.diffeo.sum (idDiffeo T)), 0⟩) (μ : Λ) :
    ∃ e : V.obj (Labeled.mk (D.source.union T) (Q.glueing.label lX μ)) ≃ₗ[ℂ]
        V.obj (Labeled.mk D.source (D.glueing.label (pushLabel D.diffeo l) μ)) ⊗[ℂ]
          V.obj (Labeled.mk T m),
      ∀ x, e (V.glueIso Q.glueing lX (V.map g x) μ) =
        TensorProduct.map (cutComponent V D l μ) LinearMap.id
          (V.unionIso (Labeled.mk Y l) (Labeled.mk T m) x) := by
  obtain rfl : lX = sumLabels (pushLabel D.diffeo l) m := by
    refine (eq_pushLabel (congrArg Morphism.isotopyClass hg).symm g.preservesLabels).trans ?_
    funext x
    rcases x with ⟨a | b, h⟩ <;> rfl
  set f := pushHom D.diffeo l 0
  have hfg : g.toMorphism = Morphism.sum f.toMorphism
      (Labeled.Hom.toMorphism (𝟙 (Labeled.mk T m))) := hg
  let ι : ∀ μ, Labeled.mk (D.source.union T)
      (Q.glueing.label (sumLabels (pushLabel D.diffeo l) m) μ) ⟶
      (Labeled.mk D.source (D.glueing.label (pushLabel D.diffeo l) μ)).sum (Labeled.mk T m) :=
    fun μ => idHom (Q.label_eq (pushLabel D.diffeo l) m μ)
  refine ⟨sumSplit V (Q.label_eq (pushLabel D.diffeo l) m μ), fun x => ?_⟩
  refine (V.glueIso_sum_left D.glueing Q.glueing _ m ι (fun _ => rfl) Q.collapse_eq
    (V.map g x) μ).trans ?_
  refine (congrArg _ (V.unionIso_map f (𝟙 (Labeled.mk T m)) g hfg x)).trans ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, V.map_id]
  rfl

variable {Y : MarkedSurface} {A B : SurfaceCut Y} {r : Y.points}
  {p q : ((standardSphere 3).union (standardSphere 3)).points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
  {G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)}

namespace LoopFrame

omit [Finite Λ] in
/-- The pushed labels on the glued surface: the glueing gives the unit to the glued pair. -/
theorem label_one (M : LoopFrame A B r G) (l : Y.points → Λ) (hl : l r = LabelSet.one)
    (m' : (standardSphere 4).points → Λ) (x) :
    M.glueing.label (fun y => sumLabels l
        (fun z => G.label m' LabelSet.one ((standardSphere 3).sumInr (standardSphere 3) z))
        ⟨M.glueing.collapse y, ((M.glueing.mem_points_iff y).1 y.2).2⟩) LabelSet.one x =
      sumLabels l
        (fun z => G.label m' LabelSet.one ((standardSphere 3).sumInr (standardSphere 3) z)) x := by
  obtain ⟨z, hz, hzr⟩ := M.glued_points
  set sl := sumLabels l
    (fun z => G.label m' LabelSet.one ((standardSphere 3).sumInr (standardSphere 3) z)) with hsl
  have hu : ∀ u, u = M.left ∨ u = M.right → sl u = LabelSet.one := by
    have h1 : sl (Y.sumInl (standardSphere 3) r) = LabelSet.one := hl
    have h2 : sl (Y.sumInr (standardSphere 3) z) = LabelSet.one := by
      change G.label m' LabelSet.one ((standardSphere 3).sumInr (standardSphere 3) z) = _
      rcases hz with h | h
      · rw [h, G.label_left]
      · rw [h, G.label_right, LabelSet.dual_one]
    rintro u (rfl | rfl) <;> rcases hzr with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      first | (rw [e1]; first | exact h1 | exact h2) | (rw [e2]; first | exact h1 | exact h2)
  by_cases hl' : x = M.left
  · subst hl'
    rw [M.glueing.label_left, hu _ (Or.inl rfl)]
  by_cases hr : x = M.right
  · subst hr
    rw [M.glueing.label_right, hu _ (Or.inr rfl), LabelSet.dual_one]
  obtain ⟨y, hy, -⟩ := M.glueing.existsUnique_collapse_eq x hl' hr
  rw [M.glueing.label_collapse _ _ y x hy]
  exact congrArg sl (Subtype.ext hy)

/-- **The loop operator**: pairs of vectors with one transported image go to such pairs, and each
component along the second cut is multiplied by a factor of its label; two given labels get
different factors. -/
theorem exists_operator (hI : IsComparisonOn V W (HasRankLE 0) I)
    (M : LoopFrame A B r G)
    (hlink : ∀ {S : MarkedSurface} (E E' : SurfaceCut S) (l : S.points → Λ), IsLinked E E' →
      cutTransport V W I E l = cutTransport V W I E' l)
    (hA : HasRankLE 0 A.source) (hB : HasRankLE 0 B.source) (hT : HasRankLE 0 (standardSphere 3))
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3)
    {μ μ' : Λ}
    (hsep : ∃ b : Λ, ∀ (f : ∀ ν, standardLabeled (loopLabels ν b) ⟶
        standardLabeled (loopLabels ν b)),
      (∀ ν, (f ν).toMorphism = ⟨Quot.mk _ loopTurn, 0⟩) → ∃ s : Λ → ℂ,
      (∀ (ν : Λ) (x : V.obj (standardLabeled (loopLabels ν b))),
        (∀ κ, κ ≠ LabelSet.one → V.glueIso G (standardLabeled (loopLabels ν b)).label x κ = 0) →
          V.glueIso G (standardLabeled (loopLabels ν b)).label (V.map (f ν) x) LabelSet.one =
            s ν • V.glueIso G (standardLabeled (loopLabels ν b)).label x LabelSet.one) ∧
      s μ ≠ s μ')
    (l : Y.points → Λ) (hl : l r = LabelSet.one) :
    ∃ (L : V.obj (Labeled.mk Y l) →ₗ[ℂ] V.obj (Labeled.mk Y l)) (s : Λ → ℂ), s μ ≠ s μ' ∧
      (∀ x y, cutTransport V W I A l x = cutTransport V W I B l y →
        cutTransport V W I A l (L x) = cutTransport V W I B l (L y)) ∧
      ∀ ν x, cutComponent V B l ν (L x) = s ν • cutComponent V B l ν x := by
  classical
  obtain ⟨b, hb⟩ := hsep
  obtain ⟨s, hs, hne⟩ := hb
    (fun ν => fixHom loopTurn loopTurn_apply (standardLabeled (loopLabels ν b)).label)
    fun _ => rfl
  -- the labels of the three-pointed sphere and a vector of its line
  set base := (standardLabeled (loopLabels LabelSet.one b)).label with hbase
  set m := fun z => G.label base LabelSet.one ((standardSphere 3).sumInr (standardSphere 3) z)
  have hdim : Module.finrank ℂ (V.obj (Labeled.mk (standardSphere 3) m)) = 1 :=
    (finrank_sphereSide ((standardSphere 3).sumInr (standardSphere 3))
      (fun _ _ h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (by decide)
      (side_inr hG) base).1 (by
        rw [hbase, standardLabeled_label, standardLabeled_label]
        exact (LabelSet.dual_dual b).symm)
  obtain ⟨v, coord, hv, hcoord⟩ := exists_line hdim
  -- the labels of the glued surface
  set lU : M.target.points → Λ := fun y =>
    sumLabels l m ⟨M.glueing.collapse y, ((M.glueing.mem_points_iff y).1 y.2).2⟩
  have hlU : M.glueing.label lU LabelSet.one = sumLabels l m :=
    funext fun x => M.label_one l hl base x
  -- creation and reading off the component of the unit
  let create : V.obj (Labeled.mk Y l) →ₗ[ℂ] V.obj (Labeled.mk M.target lU) :=
    (V.glueIso M.glueing lU).symm.toLinearMap ∘ₗ
      DirectSum.lof ℂ Λ (fun κ => V.obj (Labeled.mk _ (M.glueing.label lU κ))) LabelSet.one ∘ₗ
      (V.map (idHom hlU.symm)).hom.hom ∘ₗ
      (V.unionIso (Labeled.mk Y l) (Labeled.mk (standardSphere 3) m)).symm.toLinearMap ∘ₗ
      (TensorProduct.mk ℂ _ _).flip v
  let read : V.obj (Labeled.mk M.target lU) →ₗ[ℂ]
      V.obj (Labeled.mk Y l) ⊗[ℂ] V.obj (Labeled.mk (standardSphere 3) m) :=
    (V.unionIso (Labeled.mk Y l) (Labeled.mk (standardSphere 3) m)).toLinearMap ∘ₗ
      (V.map (idHom hlU)).hom.hom ∘ₗ
      DirectSum.component ℂ Λ (fun κ => V.obj (Labeled.mk _ (M.glueing.label lU κ)))
        LabelSet.one ∘ₗ (V.glueIso M.glueing lU).toLinearMap
  let push := conjHom M.liftB.diffeo M.upper M.upper_apply lU
  let L : V.obj (Labeled.mk Y l) →ₗ[ℂ] V.obj (Labeled.mk Y l) :=
    (TensorProduct.rid ℂ _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id coord ∘ₗ read ∘ₗ
      (V.map push).hom.hom ∘ₗ create
  have hL : ∀ x, read (V.map push (create x)) = L x ⊗ₜ v := fun x => by
    change _ = TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id coord
      (read (V.map push (create x)))) ⊗ₜ v
    generalize read (V.map push (create x)) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
        TensorProduct.smul_tmul, ← hcoord w]
    | add a a' ha ha' => rw [map_add, map_add, TensorProduct.add_tmul, ← ha, ← ha']
  have hcomp1 : ∀ x, V.glueIso M.glueing lU (create x) LabelSet.one =
      V.map (idHom hlU.symm) ((V.unionIso _ _).symm (x ⊗ₜ v)) := fun x =>
    (congrFun (congrArg DFunLike.coe ((V.glueIso M.glueing lU).apply_symm_apply _))
      LabelSet.one).trans (DirectSum.lof_apply ℂ LabelSet.one _)
  have hcomp0 : ∀ x κ, κ ≠ LabelSet.one → V.glueIso M.glueing lU (create x) κ = 0 := fun x κ hκ =>
    (congrFun (congrArg DFunLike.coe ((V.glueIso M.glueing lU).apply_symm_apply _)) κ).trans
      (DFinsupp.single_eq_of_ne hκ)
  have hid : ∀ (U : BordismB.ModularFunctor Λ)
      (u : U.obj (Labeled.mk (Y.union (standardSphere 3)) (M.glueing.label lU LabelSet.one))),
      U.map (idHom hlU.symm) (U.map (idHom hlU) u) = u := fun U u => by
    rw [← map_comp_apply, show idHom hlU ≫ idHom hlU.symm = 𝟙 _ from
      Labeled.Hom.ext (Morphism.id_comp _), U.map_id]
    rfl
  have hid' : ∀ (U : BordismB.ModularFunctor Λ)
      (u : U.obj (Labeled.mk (Y.union (standardSphere 3)) (sumLabels l m))),
      U.map (idHom hlU) (U.map (idHom hlU.symm) u) = u := fun U u => by
    rw [← map_comp_apply, show idHom hlU.symm ≫ idHom hlU = 𝟙 _ from
      Labeled.Hom.ext (Morphism.id_comp _), U.map_id]
    rfl
  have hread : ∀ x, read (create x) = x ⊗ₜ v := fun x => by
    change V.unionIso (Labeled.mk Y l) (Labeled.mk (standardSphere 3) m)
      (V.map (idHom hlU) (V.glueIso M.glueing lU (create x) LabelSet.one)) = _
    rw [hcomp1]
    exact (congrArg _ (hid' V _)).trans (LinearEquiv.apply_symm_apply _ _)
  -- the transported maps on the glued surface
  have hsum : ∀ {D : SurfaceCut Y} (Q : SumCut D (standardSphere 3)) (K : CutLift Q.cut M.glueing)
      (_ : HasRankLE 0 D.source) (z : V.obj (Labeled.mk M.target lU)),
      W.unionIso (Labeled.mk Y l) (Labeled.mk (standardSphere 3) m) (W.map (idHom hlU)
          (W.glueIso M.glueing lU (cutTransport V W I K.cut lU z) LabelSet.one)) =
        TensorProduct.map (cutTransport V W I D l) (I (Labeled.mk (standardSphere 3) m))
          (read z) := by
    intro D Q K hD z
    rw [K.glueIso_cutTransport hI Q.hasRankLE_source, ← cutTransport_idHom Q.cut hlU]
    exact Q.unionIso_cutTransport hI hD hT l m _
  refine ⟨L, s, hne, fun x y hxy => ?_, fun ν x => ?_⟩
  · have hcreate : cutTransport V W I M.liftA.cut lU (create x) =
        cutTransport V W I M.liftB.cut lU (create y) := by
      refine (W.glueIso M.glueing lU).injective (DFinsupp.ext fun κ => ?_)
      by_cases hκ : κ = LabelSet.one
      · subst hκ
        refine (bijective_map W (idHom hlU)).injective
          ((W.unionIso (Labeled.mk Y l) (Labeled.mk (standardSphere 3) m)).injective ?_)
        rw [hsum M.sumA M.liftA hA, hsum M.sumB M.liftB hB, hread, hread, TensorProduct.map_tmul,
          TensorProduct.map_tmul, hxy]
      · rw [M.liftA.glueIso_cutTransport hI M.sumA.hasRankLE_source,
          M.liftB.glueIso_cutTransport hI M.sumB.hasRankLE_source, hcomp0 x κ hκ, hcomp0 y κ hκ,
          map_zero, map_zero]
    have hpush : cutTransport V W I M.liftA.cut lU (V.map push (create x)) =
        cutTransport V W I M.liftB.cut lU (V.map push (create y)) := by
      rw [← map_cutTransport_pullback hI M.liftA.cut M.liftA.hasRankLE_source
          (conjDiffeo M.liftB.diffeo M.upper) push rfl,
        ← cutTransport_eq_of_reflTransGen (fun E E' h => hlink E E' lU h) M.chain, hcreate]
      exact (cutTransport_conjHom hI M.liftB.cut M.liftB.hasRankLE_source M.isGluedPush
        M.upper_apply lU (create y)).symm
    have h := hsum M.sumA M.liftA hA (V.map push (create x))
    rw [hpush, hsum M.sumB M.liftB hB, hL, hL, TensorProduct.map_tmul, TensorProduct.map_tmul] at h
    have hinv : ∀ u : W.obj (Labeled.mk Y l), ∀ u', u ⊗ₜ[ℂ] I (Labeled.mk (standardSphere 3) m) v =
        u' ⊗ₜ[ℂ] I (Labeled.mk (standardSphere 3) m) v → u = u' := by
      intro u u' hu
      let e := LinearEquiv.ofBijective _ (hI.bijective (Labeled.mk (standardSphere 3) m) hT)
      have h2 := congrArg (TensorProduct.rid ℂ _)
        (congrArg (TensorProduct.map LinearMap.id (coord ∘ₗ e.symm.toLinearMap)) hu)
      have he : coord (e.symm (I (Labeled.mk (standardSphere 3) m) v)) = 1 := by
        rw [show e.symm (I (Labeled.mk (standardSphere 3) m) v) = v from e.symm_apply_apply v, hv]
      simpa [TensorProduct.map_tmul, he] using h2
    exact (hinv _ _ h).symm
  · -- the second cut: the push acts on the component of the label as on its surface
    let lT := pushLabel M.liftB.diffeo lU
    let d : Labeled.mk M.target lU ⟶ Labeled.mk M.liftB.target lT := pushHom M.liftB.diffeo lU 0
    let f : ∀ κ, Labeled.mk (Y.union (standardSphere 3)) (M.glueing.label lU κ) ⟶
        Labeled.mk (B.target.union (standardSphere 3))
          (M.liftB.glueTarget.label lT κ) := fun κ =>
      ⟨⟨Quot.mk _ M.sumB.cut.diffeo, 0⟩,
        preservesLabels_of_isGluedMorphism M.liftB.isGlued d.preservesLabels κ⟩
    have hd : ∀ z κ, V.glueIso M.liftB.glueTarget _ (V.map d z) κ =
        V.map (f κ) (V.glueIso M.glueing lU z κ) := fun z κ =>
      V.glueIso_map M.glueing M.liftB.glueTarget lU _ d f (fun _ => M.liftB.isGlued) z κ
    let lB := M.liftB.glueing.label lT ν
    have hlab := label_label_eq_of_doubleCut M.liftB.glueSource M.liftB.glueing M.sumB.cut.glueing
      M.liftB.glueTarget M.liftB.collapse_fst M.liftB.collapse_snd M.liftB.collapse_left
      M.liftB.collapse_right M.liftB.collapse_comm lT
    let ι : ∀ κ, Labeled.mk _ (M.liftB.glueSource.label lB κ) ⟶
        Labeled.mk _ (M.sumB.glueing.label (M.liftB.glueTarget.label lT κ) ν) := fun κ =>
      idHom (funext (hlab κ ν))
    have hcomm : ∀ (z : V.obj (Labeled.mk M.liftB.target lT)) κ,
        V.map (ι κ) (V.glueIso M.liftB.glueSource lB (V.glueIso M.liftB.glueing lT z ν) κ) =
          V.glueIso M.sumB.glueing (M.liftB.glueTarget.label lT κ)
            (V.glueIso M.liftB.glueTarget lT z κ) ν := fun z κ =>
      V.glueIso_comm M.liftB.glueSource M.liftB.glueing M.sumB.cut.glueing M.liftB.glueTarget lT
        (fun κ' ν' => idHom (funext (hlab κ' ν'))) (fun _ _ => rfl) M.liftB.collapse_fst
        M.liftB.collapse_snd M.liftB.collapse_left M.liftB.collapse_right
        M.liftB.collapse_comm z κ ν
    have hm : ∀ z, M.liftB.glueSource.label lB LabelSet.one
        (B.source.sumInr (standardSphere 3) z) = m z := by
      intro z
      refine (hlab LabelSet.one ν _).trans ?_
      refine (M.sumB.glueing.label_collapse _ ν (B.target.sumInr (standardSphere 3) z) _
        (M.sumB.collapse_eq _)).trans ?_
      refine ((f LabelSet.one).preservesLabels M.sumB.cut.diffeo rfl
        (Y.sumInr (standardSphere 3) z)).trans ?_
      exact congrFun hlU _
    set z₀ := create x
    have hz₀ : ∀ κ, κ ≠ LabelSet.one → V.glueIso M.liftB.glueSource lB
        (V.glueIso M.liftB.glueing lT (V.map d z₀) ν) κ = 0 := fun κ hκ =>
      (bijective_map V (ι κ)).injective <| by
        refine (hcomm _ κ).trans ?_
        refine Eq.trans ?_ (map_zero (V.map (ι κ)).hom.hom).symm
        refine (congrArg (fun u => V.glueIso M.sumB.glueing _ u ν) ((hd z₀ κ).trans
          ((congrArg (V.map (f κ)) (hcomp0 x κ hκ)).trans
            (map_zero (V.map (f κ)).hom.hom)))).trans ?_
        exact congrArg (fun u : ⨁ ν', V.obj (Labeled.mk _
          (M.sumB.glueing.label (M.liftB.glueTarget.label lT κ) ν')) => u ν)
          (map_zero (V.glueIso M.sumB.glueing (M.liftB.glueTarget.label lT κ)))
    have hkey := M.glueSource_lower hG hs lB (M.liftB.glueing.label_left _ _) hm
      (V.glueIso M.liftB.glueing lT (V.map d z₀) ν) hz₀
    have hpush : V.glueIso M.liftB.glueing lT (V.map d (V.map push z₀)) ν =
        V.map (fixHom M.lower M.lower_apply lB)
          (V.glueIso M.liftB.glueing lT (V.map d z₀) ν) :=
      (congrArg (fun u => V.glueIso M.liftB.glueing lT u ν)
        (map_pushHom_conjHom V M.liftB.diffeo M.upper M.upper_apply lU z₀)).trans
        (V.glueIso_map M.liftB.glueing M.liftB.glueing lT lT (fixHom M.upper M.upper_apply lT)
          (fun _ => fixHom M.lower M.lower_apply _) (fun _ => M.isGluedPush) _ ν)
    -- compare the components through the split of the second cut beside the sphere
    let g : Labeled.mk (Y.union (standardSphere 3)) (sumLabels l m) ⟶
        Labeled.mk (B.target.union (standardSphere 3))
          (M.liftB.glueTarget.label lT LabelSet.one) := idHom hlU.symm ≫ f LabelSet.one
    have hg : g.toMorphism = ⟨Quot.mk _ (B.diffeo.sum (idDiffeo (standardSphere 3))), 0⟩ :=
      Morphism.comp_id (f LabelSet.one).toMorphism
    obtain ⟨e, he⟩ := M.sumB.unionIso_component (V := V) g hg ν
    have hval : ∀ z, e (V.map (ι LabelSet.one) (V.glueIso M.liftB.glueSource lB
        (V.glueIso M.liftB.glueing lT (V.map d z) ν) LabelSet.one)) =
        TensorProduct.map (cutComponent V B l ν) LinearMap.id (read z) := fun z => by
      rw [hcomm, hd]
      refine Eq.trans ?_ (he (V.map (idHom hlU)
        (V.glueIso M.glueing lU z LabelSet.one)))
      refine congrArg (fun u => e (V.glueIso M.sumB.glueing _ u ν)) ?_
      refine Eq.trans ?_ (map_comp_apply V (idHom hlU.symm) (f LabelSet.one) _).symm
      exact congrArg (V.map (f LabelSet.one)) (hid V _).symm
    have h := hval (V.map push z₀)
    rw [hpush, hkey, hL, TensorProduct.map_tmul] at h
    have h' := ((congrArg e ((V.map (ι LabelSet.one)).hom.hom.map_smul (s ν) _)).trans
      ((e.map_smul (s ν) _).trans (congrArg (s ν • ·) ((hval z₀).trans
        ((congrArg _ (hread x)).trans (TensorProduct.map_tmul _ _ _ _)))))).symm.trans h
    have h2 := congrArg (TensorProduct.rid ℂ _)
      (congrArg (TensorProduct.map LinearMap.id coord) h')
    simp only [LinearMap.id_apply, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul,
      hv, one_smul] at h2
    exact h2.symm

end LoopFrame

end FarTopology.ConformalBlocks
