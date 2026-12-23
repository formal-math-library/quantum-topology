/-
Lifting horns at an exhaustive edge to families of manifolds with structures.
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.StratifiedFactorization.ManifoldProperty
import Canon.Lemmas.StratifiedFactorization.Threads

/-!
# Exhaustive edges lift coCartesianly to `Mfld(B)` with disjoint union

Over a simplex of families whose first edge is exhaustive the marked members outside a horn at
the vertex `0` come in threads, whose bottoms are decompositions, so structures on the members
over the horn extend to all members over the simplex.  With `m = 0` this lifts the exhaustive
edge itself; with longer chains it shows that every edge of `Mfld(B)` over an exhaustive edge
that is coCartesian among families is coCartesian.

## Main results

* `BManifold.exists_hornFiller_mfldTensor`.
* `BManifold.isCoCartesianEdge_toFamilies`: edges over exhaustive edges are coCartesian over
  families.
* `BManifold.isCoCartesianEdge_mfldTensor_of_base`: coCartesian edges of families that are
  exhaustive have coCartesian lifts only.
* `BManifold.exists_lift_of_isExhaustiveEdge`: lifts of exhaustive edges exist.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

noncomputable section

namespace BManifold

open SetBelowChain

/-- The families under the families of `B`-manifolds. -/
abbrev toFamilies (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤) :
    mfldTensor B P ⟶ snglrTensorNerve :=
  alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B P)

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P] [Quasicategory snglrNerve] {m : ℕ}

open Classical in
/-- Horns at the vertex `0` of a simplex of families with exhaustive first edge have fillers. -/
theorem exists_hornFiller_mfldTensor (s : snglrTensorNerve _⦋m + 1⦌)
    (hs : IsExhaustiveEdge (firstEdge s)) (σ₀ : (Λ[m + 1, 0] : SSet.{1}) ⟶ mfldTensor B P)
    (h : σ₀ ≫ toFamilies B P = Λ[m + 1, 0].ι ≫ simplexMap' s) :
    ∃ σ : Δ[m + 1] ⟶ mfldTensor B P, Λ[m + 1, 0].ι ≫ σ = σ₀ ∧
      σ ≫ toFamilies B P = simplexMap' s := by
  suffices ∃ σ : Δ[m + 1] ⟶ mfldTensor B P, σ ≫ toFamilies B P = simplexMap' s ∧
      Λ[m + 1, 0].ι ≫ σ = σ₀ from this.imp fun _ hσ => ⟨hσ.2, hσ.1⟩
  let g₀ := memberValue snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B P)
    (simplexMap' s) Λ[m + 1, 0] σ₀ h
  have hg₀ := memberValue_over snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B P)
    (simplexMap' s) Λ[m + 1, 0] σ₀ h
  let j : ∀ t : Thread s,
      (((chainBoundary (ThreadSource t) m).unionProd (⊥ : (Δ[0] : SSet.{1}).Subcomplex)) :
          SSet.{1}) ⟶
        ((threadSpace s ⊓ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).preimage (fst _ _) :
          ((Δ[m + 1] : SSet.{1}) ⊗ snglrMarkedNerve).Subcomplex) : SSet.{1}) :=
    fun t => Subcomplex.lift (Subcomplex.ι _ ≫ fst _ _ ≫ threadMap s t ≫ Subcomplex.ι _) (by
      rintro d _ ⟨x, rfl⟩
      refine ⟨((threadMap s t).app d x.1.1).2, ?_⟩
      obtain hz | ⟨l, hl⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 x.2
      · exact hz.elim
      obtain ⟨⟨d⟩⟩ := d
      refine (mem_horn_iff_notMem_range _ _).2 ⟨l.succ, Fin.succ_ne_zero l, fun ⟨a, ha⟩ => hl a ?_⟩
      change threadLevel (x.1.1.obj a) = l.succ at ha
      generalize x.1.1.obj a = q at ha ⊢
      match q with
      | Sum.inl _ => exact absurd ha (Fin.succ_ne_zero l).symm
      | Sum.inr k => exact congrArg level (Fin.succ_injective _ ha))
  have hG : ∀ t : Thread s, ∃ G : nerve (SetBelowChain (ThreadSource t) m) ⟶ mfldOn B P,
      G ≫ forgetOn B P = threadMember s t ∧
        ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d)
          (hx : x ∈ (chainBoundary (ThreadSource t) m).obj d) (z : (Δ[0] : SSet.{1}).obj d),
          G.app d x = g₀.app d ((j t).app d
            ⟨(x, z), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩) := by
    intro t
    have hext : ExtendsOver (forgetOn B P) (threadMember s t) := by
      refine extendsOver (forgetOn_isRightFibration B P) _ ?_
      rw [bottom_threadMember]
      exact extendsOver_forgetOn_of_isDecomposition B P (hs (t.1 0))
    obtain ⟨g, hg, hg'⟩ := hext Δ[0] ⊥ (j t ≫ g₀) (by rw [Category.assoc, hg₀]; rfl)
    refine ⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ g,
      by rw [Category.assoc, hg, lift_fst_assoc, Category.id_comp], fun d x hx z => ?_⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app hg' d)
      ⟨(x, z), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩)
    exact congrArg (g.app d)
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
  choose G hGf hG using hG
  have hEx : ∀ (d : SimplexCategoryᵒᵖ) (w : (threadSpace s : SSet.{1}).obj d),
      w.1.1 ∉ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d →
        ∃ p : Σ t : Thread s, (nerve (SetBelowChain (ThreadSource t) m)).obj d,
          (threadMap s p.1).app d p.2 = w := fun d w hw => by
    obtain ⟨t, x, hx⟩ := exists_threadMap_eq w hw
    exact ⟨⟨t, x⟩, hx⟩
  let val : ∀ (d : SimplexCategoryᵒᵖ), (threadSpace s : SSet.{1}).obj d → (mfldOn B P).obj d :=
    fun d w => if hw : w.1.1 ∈ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d then
        g₀.app d ⟨w.1, w.2, hw⟩
      else (G (hEx d w hw).choose.1).app d (hEx d w hw).choose.2
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (t : Thread s)
      (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d),
      (G t).app d x = val d ((threadMap s t).app d x) := by
    intro d t x
    by_cases hw : ((threadMap s t).app d x).1.1 ∈
        (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d
    · have hx : x ∈ (chainBoundary (ThreadSource t) m).obj d := by
        obtain ⟨⟨d⟩⟩ := d
        obtain ⟨l, hl, hl'⟩ := (mem_horn_iff_notMem_range _ _).1 hw
        exact ⟨l.pred hl, fun a e => hl' ⟨a, (congrArg threadLevel e).trans (Fin.succ_pred l hl)⟩⟩
      refine (hG t d x hx (SSet.stdSimplex.objEquiv.symm (d.unop.const ⦋0⦌ 0))).trans ?_
      dsimp only [val]
      rw [dif_pos hw]
      exact congrArg (g₀.app d) (Subtype.ext rfl)
    · refine Eq.trans ?_ (dif_neg hw).symm
      have key : ∀ (p : Σ t : Thread s, (nerve (SetBelowChain (ThreadSource t) m)).obj d),
          (threadMap s p.1).app d p.2 = (threadMap s t).app d x →
            (G t).app d x = (G p.1).app d p.2 := by
        rintro ⟨t', x'⟩ hp
        obtain ⟨rfl, rfl⟩ := threadMap_injective _ hw x x' rfl hp
        rfl
      exact key _ (hEx d _ hw).choose_spec
  let g : (threadSpace s : SSet.{1}) ⟶ mfldOn B P :=
    { app := fun d => ↾val d,
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        change val d' ((threadSpace s : SSet.{1}).map θ w) = (mfldOn B P).map θ (val d w)
        by_cases hw : w.1.1 ∈ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d
        · dsimp only [val]
          rw [dif_pos hw, dif_pos (show ((threadSpace s : SSet.{1}).map θ w).1.1 ∈ _ from
            Λ[m + 1, 0].map θ hw)]
          exact NatTrans.naturality_apply g₀ θ ⟨w.1, w.2, hw⟩
        · obtain ⟨⟨t, x⟩, hx⟩ := hEx d w hw
          subst hx
          rw [← NatTrans.naturality_apply (threadMap s t) θ x, ← hval, ← hval]
          exact NatTrans.naturality_apply (G t) θ x }
  refine exists_extension_of_memberValue snglrMarkedNerve.forget snglrMarkedNerve.member
    (forgetOn B P) (simplexMap' s) Λ[m + 1, 0] σ₀ h g ?_ ?_
  · apply NatTrans.ext
    funext d
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    change (forgetOn B P).app d (val d w) = snglrMarkedNerve.member.app d w.1.2
    by_cases hw : w.1.1 ∈ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d
    · dsimp only [val]
      rw [dif_pos hw]
      exact ConcreteCategory.congr_hom (congr_app hg₀ d) ⟨w.1, w.2, hw⟩
    · obtain ⟨⟨t, x⟩, hx⟩ := hEx d w hw
      subst hx
      rw [← hval]
      exact ConcreteCategory.congr_hom (congr_app (hGf t) d) x
  · apply NatTrans.ext
    funext d
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    exact dif_pos w.2.2

/-- An edge of families of `B`-manifolds over an exhaustive edge is coCartesian over families. -/
theorem isCoCartesianEdge_toFamilies (e : (mfldTensor B P) _⦋1⦌)
    (he : IsExhaustiveEdge ((toFamilies B P).app _ e)) : IsCoCartesianEdge (toFamilies B P) e := by
  intro n σ₀ T hT hedge
  have hs : IsExhaustiveEdge (firstEdge (SSet.yonedaEquiv T)) := by
    convert he using 1
    rw [← hedge]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app hT.symm _) (hornInitialEdge n))
    exact (SSet.yonedaEquiv_naturality (firstTwo (n + 1)) T).trans (SSet.yonedaEquiv_comp _ T)
      |>.trans (congrArg (T.app _) (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))))
  obtain ⟨σ, hσ, hσ'⟩ := exists_hornFiller_mfldTensor (SSet.yonedaEquiv T) hs σ₀
    (by rw [simplexMap', Equiv.symm_apply_apply, hT])
  exact ⟨σ, hσ, by rw [hσ', simplexMap', Equiv.symm_apply_apply]⟩

/-- An edge of families of `B`-manifolds over a coCartesian exhaustive edge of families is
coCartesian. -/
theorem isCoCartesianEdge_mfldTensor_of_base (e : (mfldTensor B P) _⦋1⦌)
    (he : IsExhaustiveEdge ((toFamilies B P).app _ e))
    (hc : IsCoCartesianEdge snglrTensorNerve.proj ((toFamilies B P).app _ e)) :
    IsCoCartesianEdge (mfldTensor.proj B P) e := by
  intro n σ₀ τ hσ₀ hedge
  obtain ⟨T, hT, hT'⟩ := hc n (σ₀ ≫ toFamilies B P) τ ((Category.assoc _ _ _).trans hσ₀)
    (congrArg ((toFamilies B P).app _) hedge)
  obtain ⟨σ, hσ, hσ'⟩ := isCoCartesianEdge_toFamilies e he n σ₀ T hT.symm hedge
  refine ⟨σ, hσ, ?_⟩
  change σ ≫ toFamilies B P ≫ snglrTensorNerve.proj = τ
  rw [← Category.assoc σ (toFamilies B P), hσ', hT']

/-- Exhaustive edges of families lift, with any structures on the source. -/
theorem exists_lift_of_isExhaustiveEdge (x : (mfldTensor B P) _⦋0⦌) (e : snglrTensorNerve _⦋1⦌)
    (he : IsExhaustiveEdge e) (hx : snglrTensorNerve.δ 1 e = (toFamilies B P).app _ x) :
    ∃ e' : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e' = x ∧ (toFamilies B P).app _ e' = e := by
  have hfirst : firstEdge (m := 0) e = e := by
    have h1 : firstTwo 0 = 𝟙 ⦋1⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
    exact (congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => snglrTensorNerve.map g.op e) h1).trans
      (Functor.map_id_apply _ _ _)
  obtain ⟨σ, hσ, hσ'⟩ := exists_hornFiller_mfldTensor (m := 0) e (hfirst.symm ▸ he)
    (SSet.const x) (by
      rw [horn_one_zero_ι, SSet.const_comp, SSet.const_comp, ← hx]
      exact congrArg SSet.const (congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => snglrTensorNerve.map g.op e)
        SimplexCategory.δ_one_eq_const))
  refine ⟨SSet.yonedaEquiv σ, ?_, ?_⟩
  · let v : (Λ[1, 0] : SSet.{1}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm 0,
      (mem_horn_iff_notMem_range _ _).2 ⟨1, by decide, fun ⟨a, ha⟩ =>
        absurd ha (show ¬ (0 : Fin 2) = 1 by decide)⟩⟩
    refine Eq.trans ?_ ((congrArg (fun φ : (Λ[1, 0] : SSet.{1}) ⟶ mfldTensor B P => φ.app _ v)
      hσ).trans ((congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (mfldTensor B P).map g.op x)
        (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)))
    exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) σ).trans
      ((SSet.yonedaEquiv_comp _ σ).trans (congrArg (σ.app _)
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))))))
  · rw [← SSet.yonedaEquiv_comp, hσ', simplexMap', Equiv.apply_symm_apply]

end BManifold
