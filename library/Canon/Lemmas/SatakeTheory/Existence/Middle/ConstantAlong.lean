import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.VariablePower

/-!
# Spaces that are constant along a homotopy

A simplicial set over `W` is constant along a homotopy into `W` when its pullback along the homotopy
is a product with the interval.  Its pullbacks to the two ends are then isomorphic.

## Main definitions and results

* `SatakeTheory.IsConstantAlong`: the notion.
* `SatakeTheory.IsConstantAlong.exists_ends`: the two ends.
* `SatakeTheory.IsConstantAlong.of_isPullback`: base change.
* `SatakeTheory.isConstantAlong_of_isDiscreteRightFibration`: a discrete right fibration whose edges
  over the paths of the homotopy are determined by their starts is constant along it.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {K M N W V : SSet.{u}}

/-- A simplicial set over `W` is *constant along* a homotopy into `W` when its pullback along the
homotopy is a product with the interval. -/
def IsConstantAlong (g : M ⟶ W) (L : K ⊗ Δ[1] ⟶ W) : Prop :=
  ∃ (P : SSet.{u}) (d : P ⟶ K) (J : P ⊗ Δ[1] ⟶ M), IsPullback J (d ▷ Δ[1]) g L

/-- A product with a fixed factor, restricted to a point of that factor. -/
theorem isPullback_lift_const_right {P : SSet.{u}} (d : P ⟶ K) (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    IsPullback (lift (𝟙 P) (SSet.const x)) d (d ▷ Δ[1]) (lift (𝟙 K) (SSet.const x)) := by
  refine IsPullback.mk' ?_ (fun T a b h _ => ?_) fun T a b w => ⟨a ≫ fst _ _, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simpa using h =≫ fst _ _
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · have := w =≫ snd _ _
      simp only [Category.assoc, whiskerRight_snd, lift_snd, SSet.comp_const] at this
      simp [this]
  · simpa using w =≫ fst _ _

/-- The two ends of a space whose pullback along a homotopy is a product with the interval. -/
theorem exists_ends_of_isPullback {g : M ⟶ W} {L : K ⊗ Δ[1] ⟶ W} {P : SSet.{u}} {d : P ⟶ K}
    {J : P ⊗ Δ[1] ⟶ M} (hJ : IsPullback J (d ▷ Δ[1]) g L) {M₀ M₁ : SSet.{u}} {m₀ : M₀ ⟶ M}
    {d₀ : M₀ ⟶ K} {m₁ : M₁ ⟶ M} {d₁ : M₁ ⟶ K} (h₀ : IsPullback m₀ d₀ g (ι₀ ≫ L))
    (h₁ : IsPullback m₁ d₁ g (ι₁ ≫ L)) :
    ∃ (i : M₀ ≅ P) (e : M₀ ≅ M₁), i.hom ≫ d = d₀ ∧ i.hom ≫ ι₀ ≫ J = m₀ ∧
      i.hom ≫ ι₁ ≫ J = e.hom ≫ m₁ ∧ e.hom ≫ d₁ = d₀ := by
  have e₀ : IsPullback (ι₀ ≫ J) d g (ι₀ ≫ L) := (isPullback_lift_const_right d _).paste_horiz hJ
  have e₁ : IsPullback (ι₁ ≫ J) d g (ι₁ ≫ L) := (isPullback_lift_const_right d _).paste_horiz hJ
  let i₀ : M₀ ≅ P := h₀.isoIsPullback _ _ e₀
  let i₁ : P ≅ M₁ := e₁.isoIsPullback _ _ h₁
  have b₀ : i₀.hom ≫ d = d₀ := h₀.isoIsPullback_hom_snd _ _ e₀
  refine ⟨i₀, i₀ ≪≫ i₁, b₀, h₀.isoIsPullback_hom_fst _ _ e₀, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, e₁.isoIsPullback_hom_fst _ _ h₁]
  · rw [Iso.trans_hom, Category.assoc, e₁.isoIsPullback_hom_snd _ _ h₁, b₀]

/-- **The two ends** of a space that is constant along a homotopy are isomorphic over the source,
and the pullback along the homotopy is the product of either with the interval. -/
theorem IsConstantAlong.exists_ends {g : M ⟶ W} {L : K ⊗ Δ[1] ⟶ W} (h : IsConstantAlong g L)
    {M₀ M₁ : SSet.{u}} {m₀ : M₀ ⟶ M} {d₀ : M₀ ⟶ K} {m₁ : M₁ ⟶ M} {d₁ : M₁ ⟶ K}
    (h₀ : IsPullback m₀ d₀ g (ι₀ ≫ L)) (h₁ : IsPullback m₁ d₁ g (ι₁ ≫ L)) :
    ∃ (J : M₀ ⊗ Δ[1] ⟶ M) (e : M₀ ≅ M₁), J ≫ g = d₀ ▷ Δ[1] ≫ L ∧ ι₀ ≫ J = m₀ ∧
      ι₁ ≫ J = e.hom ≫ m₁ ∧ e.hom ≫ d₁ = d₀ := by
  obtain ⟨P, d, J, hJ⟩ := h
  obtain ⟨i, e, hi, h₂, h₃, h₄⟩ := exists_ends_of_isPullback hJ h₀ h₁
  refine ⟨i.hom ▷ Δ[1] ≫ J, e, ?_, h₂, h₃, h₄⟩
  rw [Category.assoc, hJ.w, ← comp_whiskerRight_assoc, hi]

/-- A base change of a space that is constant along the image of a homotopy. -/
theorem IsConstantAlong.of_isPullback {g : M ⟶ W} {n : N ⟶ V} {m : M ⟶ N} {w : W ⟶ V}
    (sq : IsPullback m g n w) {L : K ⊗ Δ[1] ⟶ W} (h : IsConstantAlong n (L ≫ w)) :
    IsConstantAlong g L := by
  obtain ⟨P, d, J, hJ⟩ := h
  refine ⟨P, d, sq.lift J (d ▷ Δ[1] ≫ L) (by rw [hJ.w, Category.assoc]), ?_⟩
  refine IsPullback.of_right (h₁₂ := m) (v₁₃ := n) (h₂₂ := w) ?_ (sq.lift_snd _ _ _) sq
  rw [sq.lift_fst]
  exact hJ

/-- **Discrete right fibrations** whose edges over the paths of a homotopy are determined by their
starts are constant along it. -/
theorem isConstantAlong_of_isDiscreteRightFibration {p : N ⟶ W} (hp : IsDiscreteRightFibration p)
    {L : K ⊗ Δ[1] ⟶ W}
    (hL : ∀ (y : K _⦋0⦌) (z : N _⦋0⦌), p.app _ z = (ι₀ ≫ L).app _ y →
      ∃! e : N _⦋1⦌, p.app _ e = (homotopyEdge L y).edge ∧ N.δ 1 e = z) :
    IsConstantAlong p L := by
  -- the fibres over the end, moved back along the homotopy
  let P := pullback (ι₁ ≫ L) p
  let d : P ⟶ K := pullback.fst _ _
  let i := (⊥ : P.Subcomplex).ι
  have empty : ∀ {Z U : SSet.{u}} (v v' : ((⊥ : P.Subcomplex) : SSet.{u}) ⊗ Z ⟶ U), v = v' :=
    fun v v' => by ext d z; exact z.1.2.elim
  have empty' : ∀ {U : SSet.{u}} (v v' : ((⊥ : P.Subcomplex) : SSet.{u}) ⟶ U), v = v' :=
    fun v v' => by ext d z; exact z.2.elim
  obtain ⟨J, hJ, -, hJ₁⟩ := exists_homotopy_lift hp.isRightFibration i (d ▷ Δ[1] ≫ L)
    (fst _ _ ≫ i ≫ pullback.snd _ _) (pullback.snd _ _ : P ⟶ N) (empty _ _)
    pullback.condition.symm (empty' _ _)
  have hJ₁' : ∀ x : P _⦋0⦌, (ι₁ ≫ J).app _ x = (pullback.snd (ι₁ ≫ L) p).app _ x :=
    fun x => by rw [hJ₁]
  have hd : IsDiscreteRightFibration d := isDiscreteRightFibration_pullback_fst hp _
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
    rw [← hJ₁', ← hJ₁']
    obtain rfl | rfl := vertex θ
    · have e : (homotopyEdge J x).edge = (homotopyEdge J x').edge := by
        refine (hL (d.app _ x) (J.app _ (x, stdSimplex.obj₀Equiv.symm 0)) ?_).unique
          ⟨hE x, (homotopyEdge J x).src_eq⟩ ⟨(hE x').trans (by rw [h]), ?_⟩
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hJ (op ⦋0⦌)) _
        · exact (homotopyEdge J x').src_eq.trans h'.symm
      exact (homotopyEdge J x).tgt_eq.symm.trans ((congrArg (N.δ 0) e).trans
        (homotopyEdge J x').tgt_eq)
    · exact h'
  have surj : ∀ (y : K _⦋0⦌) (θ : (Δ[1] : SSet.{u}) _⦋0⦌) (z : N _⦋0⦌),
      p.app _ z = L.app _ (y, θ) → ∃ x : P _⦋0⦌, d.app _ x = y ∧ J.app _ (x, θ) = z := by
    intro y θ z h
    obtain rfl | rfl := vertex θ
    · obtain ⟨e, ⟨he, hz⟩, -⟩ := hL y z h
      have h₁ : p.app _ (N.δ 0 e) = (ι₁ ≫ L).app _ y := by
        rw [← (homotopyEdge L y).tgt_eq, ← he]
        exact (NatTrans.naturality_apply p _ e)
      let x : P _⦋0⦌ := variablePower.pullbackPoint (ι₁ ≫ L) p y (N.δ 0 e) h₁
      have hx : d.app _ x = y := variablePower.fst_pullbackPoint _ _ _ _ _
      refine ⟨x, hx, ?_⟩
      have e' : (homotopyEdge J x).edge = e := by
        refine hp.eq_of_app_eq ((hE x).trans (by rw [hx, he])) ?_
        rw [vertexOf_last_one, vertexOf_last_one]
        exact (homotopyEdge J x).tgt_eq.trans ((hJ₁' x).trans
          (variablePower.snd_pullbackPoint _ _ _ _ _))
      exact (homotopyEdge J x).src_eq.symm.trans ((congrArg (N.δ 1) e').trans hz)
    · let x : P _⦋0⦌ := variablePower.pullbackPoint (ι₁ ≫ L) p y z h
      exact ⟨x, variablePower.fst_pullbackPoint _ _ _ _ _,
        (hJ₁' x).trans (variablePower.snd_pullbackPoint _ _ _ _ _)⟩
  refine ⟨P, d, J, IsPullback.of_forall_isPullback_app fun n =>
    (Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app hJ n, ?_, ?_⟩⟩
  · rintro ⟨x, θ⟩ ⟨x', θ'⟩ ⟨h, h'⟩
    induction n using Opposite.rec with | _ n =>
    induction n using SimplexCategory.rec with | _ n =>
    obtain rfl : θ = θ' := congrArg Prod.snd h'
    have hx : d.app _ x = d.app _ x' := congrArg Prod.fst h'
    refine Prod.ext (hd.eq_of_app_eq hx (inj _ _ (vertexOf θ (Fin.last n)) ?_ ?_)) rfl
    · rw [← vertexOf_app, ← vertexOf_app, hx]
    · exact (vertexOf_app J (x, θ) _).symm.trans
        ((congrArg (fun z => vertexOf z (Fin.last n)) h).trans (vertexOf_app J (x', θ) _))
  · rintro z ⟨y, θ⟩ h
    induction n using Opposite.rec with | _ n =>
    induction n using SimplexCategory.rec with | _ n =>
    obtain ⟨x₀, h₀, h₀'⟩ := surj (vertexOf y (Fin.last n)) (vertexOf θ (Fin.last n))
      (vertexOf z (Fin.last n)) (by
        rw [← vertexOf_app]
        exact (congrArg (fun z => vertexOf z (Fin.last n)) h).trans (vertexOf_app L (y, θ) _))
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hd n y x₀ h₀
    refine ⟨(x, θ), hp.eq_of_app_eq ?_ ?_, Prod.ext hx rfl⟩
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hJ _)
        ((x, θ) : (P ⊗ Δ[1] : SSet.{u}) _⦋n⦌)).trans (Eq.trans ?_ h.symm)
      exact congrArg (L.app _) (Prod.ext hx rfl)
    · refine (vertexOf_app J (x, θ) _).trans (Eq.trans ?_ h₀')
      exact congrArg (J.app _) (Prod.ext hx' rfl)

end SatakeTheory

end
