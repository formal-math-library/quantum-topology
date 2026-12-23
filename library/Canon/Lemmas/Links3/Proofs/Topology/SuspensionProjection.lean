import Canon.Lemmas.Topology.CollapseSuspend
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SuspensionShift
import Canon.Published3.Topology.SuspensionProjection

/-!
# The projection onto an iterated suspension

The `N`-fold reduced suspension of a based space `X` is a quotient of `X × [0, 1]^N` and an extra
point in a proof of the library, and the `N`-th iterate of the reduced suspension officially. The
two spaces are homeomorphic, and the homeomorphism carries one projection of `X × [0, 1]^N` to the
other.
-/

noncomputable section

open CategoryTheory Topology unitInterval Canon.LinkHomology Canon.ModTwoCochain

namespace Published3.Links.SuspensionProjection

/-- The projection sends exactly the collapsed points to the base point. -/
theorem eq_pt_iff (Z : PointedTopCat.{0}) (n : ℕ) (p : Z.right × (Fin n → I)) :
    suspensionProjection Z n p = ((PointedTopCat.iteratedSuspension n).obj Z).pt ↔
      IsCollapsed Z.pt p := by
  induction n with
  | zero => exact (or_iff_left fun ⟨i, _⟩ => i.elim0).symm
  | succ n ih =>
    refine (PointedTopCat.suspension_mk_eq_pt_iff _ _).trans ((or_congr (ih _) Iff.rfl).trans ?_)
    rw [IsCollapsed, IsCollapsed, or_assoc, Fin.exists_fin_succ']

/-- The projection is injective away from the collapsed points. -/
theorem eq_or_isCollapsed (Z : PointedTopCat.{0}) (n : ℕ) {p q : Z.right × (Fin n → I)}
    (h : suspensionProjection Z n p = suspensionProjection Z n q) :
    p = q ∨ IsCollapsed Z.pt p ∧ IsCollapsed Z.pt q := by
  induction n with
  | zero => exact .inl (Prod.ext h (Subsingleton.elim _ _))
  | succ n ih =>
    obtain h1 | h1 := (PointedTopCat.suspension_mk_eq_mk_iff _ _ _).1 h
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      obtain h4 | ⟨h4, h5⟩ := ih h2
      · refine .inl (Prod.ext (Prod.ext_iff.1 h4).1 (funext fun i => ?_))
        exact Fin.lastCases h3 (congrFun (Prod.ext_iff.1 h4).2) i
      · exact .inr ⟨h4.imp_right fun ⟨i, hi⟩ => ⟨_, hi⟩, h5.imp_right fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
    · exact .inr ⟨(eq_pt_iff Z _ p).1 ((PointedTopCat.suspension_mk_eq_pt_iff _ _).2 h1.1),
        (eq_pt_iff Z _ q).1 ((PointedTopCat.suspension_mk_eq_pt_iff _ _).2 h1.2)⟩

/-- The projection is a quotient map. -/
theorem isQuotientMap (Z : PointedTopCat.{0}) (n : ℕ) :
    IsQuotientMap (suspensionProjection Z n) := by
  induction n with
  | zero => exact (Homeomorph.prodUnique Z.right (Fin 0 → I)).isQuotientMap
  | succ n ih =>
    let g (p : (Z.right × (Fin n → I)) × I) : Z.right × (Fin (n + 1) → I) :=
      (p.1.1, Fin.snoc (α := fun _ => I) p.1.2 p.2)
    have hg : Continuous g := by fun_prop
    refine .of_comp hg (map_continuous _) ?_
    have h : suspensionProjection Z (n + 1) ∘ g =
        Quot.mk _ ∘ Prod.map (suspensionProjection Z n) id := by
      refine funext fun p => congrArg (Quot.mk _) (Prod.ext ?_ ?_)
      · exact congrArg (suspensionProjection Z n)
          (Prod.ext rfl (funext fun i => Fin.snoc_castSucc (α := fun _ => I) _ _ _))
      · exact Fin.snoc_last (α := fun _ => I) _ _
    exact h ▸ isQuotientMap_quot_mk.comp (isQuotientMap_prodMap_id ih I)

variable {X : Type} [TopologicalSpace X] (x₀ : X) (N : ℕ)

/-- **The projections agree**: a homeomorphism of the suspensions carries one to the other. -/
theorem exists_homeomorph : ∃ e : IteratedSuspension N X x₀ ≃ₜ
      ((PointedTopCat.iteratedSuspension N).obj (PointedTopCat.of X x₀)).right,
    e (IteratedSuspension.base N X x₀) =
      ((PointedTopCat.iteratedSuspension N).obj (PointedTopCat.of X x₀)).pt ∧
    ∀ p, e (suspensionProj N X x₀ (.inl p)) =
      suspensionProjection (PointedTopCat.of X x₀) N p := by
  let Z := PointedTopCat.of X x₀
  have hpt (p : X × (Fin N → I)) : suspensionProjection Z N p =
      ((PointedTopCat.iteratedSuspension N).obj Z).pt ↔
        suspensionProj N X x₀ (.inl p) = IteratedSuspension.base N X x₀ :=
    (eq_pt_iff Z N p).trans (suspensionProj_eq_base_iff p).symm
  let G : (X × (Fin N → I)) ⊕ PUnit.{1} → ((PointedTopCat.iteratedSuspension N).obj Z).right :=
    Sum.elim (suspensionProjection Z N) fun _ => ((PointedTopCat.iteratedSuspension N).obj Z).pt
  have hG : IsQuotientMap G :=
    .of_comp continuous_inl (continuous_sumElim.2 ⟨map_continuous _, continuous_const⟩)
      (isQuotientMap Z N)
  let F : IteratedSuspension N X x₀ → ((PointedTopCat.iteratedSuspension N).obj Z).right :=
    Quot.lift G (by
      rintro _ _ ⟨z, rfl, rfl, h⟩
      exact (hpt z).2 ((suspensionProj_eq_base_iff z).2 h))
  have hF : IsHomeomorph F := by
    refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨.of_comp continuous_quot_mk
      (continuous_quot_lift _ hG.continuous) hG, fun a b => ?_⟩
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    intro h
    rcases a with p | u <;> rcases b with q | v
    · obtain rfl | h := eq_or_isCollapsed Z N h
      · rfl
      · exact ((suspensionProj_eq_base_iff p).2 h.1).trans
          ((suspensionProj_eq_base_iff q).2 h.2).symm
    · exact (hpt p).1 h
    · exact ((hpt q).1 h.symm).symm
    · rfl
  exact ⟨hF.homeomorph F, rfl, fun _ => rfl⟩

end Published3.Links.SuspensionProjection
