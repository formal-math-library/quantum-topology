import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantAlong
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.KeptTuples

/-!
# Elements that are constant along a homotopy

A discrete left fibration whose edges over the paths of a homotopy are determined by their ends is
constant along it.  So the elements of a functor are constant along a homotopy on whose paths the
functor is bijective.

## Main results

* `SatakeTheory.isConstantAlong_of_isDiscreteLeftFibration`
* `SatakeTheory.isConstantAlong_nerveElements`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

/-- **Discrete left fibrations** whose edges over the paths of a homotopy are determined by their
ends are constant along it. -/
theorem isConstantAlong_of_isDiscreteLeftFibration {K N W : SSet.{u}} {p : N ⟶ W}
    (hp : IsDiscreteLeftFibration p) {L : K ⊗ Δ[1] ⟶ W}
    (hL : ∀ (y : K _⦋0⦌) (z : N _⦋0⦌), p.app _ z = (ι₁ ≫ L).app _ y →
      ∃! e : N _⦋1⦌, p.app _ e = (homotopyEdge L y).edge ∧ N.δ 0 e = z) :
    IsConstantAlong p L := by
  -- the fibres over the start, moved along the homotopy
  let P := pullback (ι₀ ≫ L) p
  let d : P ⟶ K := pullback.fst _ _
  let i := (⊥ : P.Subcomplex).ι
  have empty : ∀ {Z U : SSet.{u}} (v v' : ((⊥ : P.Subcomplex) : SSet.{u}) ⊗ Z ⟶ U), v = v' :=
    fun v v' => by ext d z; exact z.1.2.elim
  have empty' : ∀ {U : SSet.{u}} (v v' : ((⊥ : P.Subcomplex) : SSet.{u}) ⟶ U), v = v' :=
    fun v v' => by ext d z; exact z.2.elim
  obtain ⟨J, hJ, -, hJ₀⟩ := hp.leftFibrations.exists_homotopy_lift i (d ▷ Δ[1] ≫ L)
    (fst _ _ ≫ i ≫ pullback.snd _ _) (pullback.snd _ _ : P ⟶ N) (empty _ _)
    pullback.condition.symm (empty' _ _)
  have hJ₀' : ∀ x : P _⦋0⦌, (ι₀ ≫ J).app _ x = (pullback.snd (ι₀ ≫ L) p).app _ x :=
    fun x => by rw [hJ₀]
  have hd : IsDiscreteLeftFibration d := hp.pullback_fst _
  have hE : ∀ x : P _⦋0⦌, p.app _ (homotopyEdge J x).edge = (homotopyEdge L (d.app _ x)).edge := by
    intro x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hJ (op ⦋1⦌)) _).trans ?_
    refine congrArg (L.app _) (Prod.ext ?_ rfl)
    exact NatTrans.naturality_apply d (SimplexCategory.σ 0).op x
  have vertex : ∀ θ : (Δ[1] : SSet.{u}) _⦋0⦌, θ = stdSimplex.obj₀Equiv.symm 0 ∨
      θ = stdSimplex.obj₀Equiv.symm 1 := fun θ => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective θ
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  have inj : ∀ (x x' : P _⦋0⦌) (θ : (Δ[1] : SSet.{u}) _⦋0⦌), d.app _ x = d.app _ x' →
      J.app _ (x, θ) = J.app _ (x', θ) → x = x' := by
    intro x x' θ h h'
    refine variablePower.pullbackPoint_ext _ _ h ?_
    rw [← hJ₀', ← hJ₀']
    obtain rfl | rfl := vertex θ
    · exact h'
    · have e : (homotopyEdge J x).edge = (homotopyEdge J x').edge := by
        refine (hL (d.app _ x) (J.app _ (x, stdSimplex.obj₀Equiv.symm 1)) ?_).unique
          ⟨hE x, (homotopyEdge J x).tgt_eq⟩ ⟨(hE x').trans (by rw [h]), ?_⟩
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hJ (op ⦋0⦌)) _
        · exact (homotopyEdge J x').tgt_eq.trans h'.symm
      exact (homotopyEdge J x).src_eq.symm.trans ((congrArg (N.δ 1) e).trans
        (homotopyEdge J x').src_eq)
  have surj : ∀ (y : K _⦋0⦌) (θ : (Δ[1] : SSet.{u}) _⦋0⦌) (z : N _⦋0⦌),
      p.app _ z = L.app _ (y, θ) → ∃ x : P _⦋0⦌, d.app _ x = y ∧ J.app _ (x, θ) = z := by
    intro y θ z h
    obtain rfl | rfl := vertex θ
    · let x : P _⦋0⦌ := variablePower.pullbackPoint (ι₀ ≫ L) p y z h
      exact ⟨x, variablePower.fst_pullbackPoint _ _ _ _ _,
        (hJ₀' x).trans (variablePower.snd_pullbackPoint _ _ _ _ _)⟩
    · obtain ⟨e, ⟨he, hz⟩, -⟩ := hL y z h
      have h₁ : p.app _ (N.δ 1 e) = (ι₀ ≫ L).app _ y := by
        rw [← (homotopyEdge L y).src_eq, ← he]
        exact (NatTrans.naturality_apply p _ e)
      let x : P _⦋0⦌ := variablePower.pullbackPoint (ι₀ ≫ L) p y (N.δ 1 e) h₁
      have hx : d.app _ x = y := variablePower.fst_pullbackPoint _ _ _ _ _
      refine ⟨x, hx, ?_⟩
      have e' : (homotopyEdge J x).edge = e := by
        refine hp.eq_of_app_eq ((hE x).trans (by rw [hx, he])) ?_
        rw [vertexOf_zero_one, vertexOf_zero_one]
        exact (homotopyEdge J x).src_eq.trans ((hJ₀' x).trans
          (variablePower.snd_pullbackPoint _ _ _ _ _))
      exact (homotopyEdge J x).tgt_eq.symm.trans ((congrArg (N.δ 0) e').trans hz)
  refine ⟨P, d, J, IsPullback.of_forall_isPullback_app fun n =>
    (Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app hJ n, ?_, ?_⟩⟩
  · rintro ⟨x, θ⟩ ⟨x', θ'⟩ ⟨h, h'⟩
    induction n using Opposite.rec with | _ n =>
    induction n using SimplexCategory.rec with | _ n =>
    obtain rfl : θ = θ' := congrArg Prod.snd h'
    have hx : d.app _ x = d.app _ x' := congrArg Prod.fst h'
    refine Prod.ext (hd.eq_of_app_eq hx (inj _ _ (vertexOf θ 0) ?_ ?_)) rfl
    · rw [← vertexOf_app, ← vertexOf_app, hx]
    · exact (vertexOf_app J (x, θ) _).symm.trans
        ((congrArg (fun z => vertexOf z 0) h).trans (vertexOf_app J (x', θ) _))
  · rintro z ⟨y, θ⟩ h
    induction n using Opposite.rec with | _ n =>
    induction n using SimplexCategory.rec with | _ n =>
    obtain ⟨x₀, h₀, h₀'⟩ := surj (vertexOf y 0) (vertexOf θ 0) (vertexOf z 0) (by
        rw [← vertexOf_app]
        exact (congrArg (fun z => vertexOf z 0) h).trans (vertexOf_app L (y, θ) _))
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hd n y x₀ h₀
    refine ⟨(x, θ), hp.eq_of_app_eq ?_ ?_, Prod.ext hx rfl⟩
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hJ _)
        ((x, θ) : (P ⊗ Δ[1] : SSet.{u}) _⦋n⦌)).trans (Eq.trans ?_ h.symm)
      exact congrArg (L.app _) (Prod.ext hx rfl)
    · refine (vertexOf_app J (x, θ) _).trans (Eq.trans ?_ h₀')
      exact congrArg (J.app _) (Prod.ext hx' rfl)

variable {B : Type (u + 1)} [Category.{u} B] {S K : SSet.{u + 1}} {r : S ⟶ nerve B}
  {F : B ⥤ Type (u + 1)}

/-- **The elements of a functor are constant along a homotopy** on whose paths it is bijective. -/
theorem isConstantAlong_nerveElements {L : K ⊗ Δ[1] ⟶ S}
    (h : ∀ y : K _⦋0⦌, Function.Bijective
      (F.map ((r.app _ (homotopyEdge L y).edge : ComposableArrows B 1).map' 0 1))) :
    IsConstantAlong (nerveElements r F).hom L :=
  isConstantAlong_of_isDiscreteLeftFibration (isDiscreteLeftFibration_nerveElements r F)
    fun y _ hz => existsUnique_elements_edge
      (hz.trans (homotopyEdge L y).tgt_eq.symm) rfl (h y)

end SatakeTheory

end
