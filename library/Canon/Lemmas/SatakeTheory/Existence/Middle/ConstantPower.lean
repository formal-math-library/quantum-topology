import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantAlong

/-!
# Powers with an exponent that is constant along a homotopy

If the exponent of a power with variable exponent is constant along a homotopy and so is its base
in the target, then the power is constant along the homotopy.

## Main results

* `SatakeTheory.variablePower.isConstantAlong`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory.variablePower

variable {K N S A V : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : V ⟶ A} {t : K ⊗ Δ[1] ⟶ S} {b : K ⟶ A}

/-- The value at a simplex of the exponent depends only on the simplex of the power. -/
theorem value_congr {m : SimplexCategoryᵒᵖ} {x y : (variablePower p a q).obj m} (hxy : x = y)
    (z : N.obj m) (h : p.app m z = (hom p a q).app m x) (h' : p.app m z = (hom p a q).app m y) :
    value x z h = value y z h' := by
  subst hxy
  rfl

variable (p a) in
/-- The *constant section* of a power with variable exponent that has a given section as values. -/
def constant (v : A ⟶ V) (hv : v ≫ q = 𝟙 A) : S ⟶ variablePower p a q :=
  lift (𝟙 S) (pullback.fst _ _ ≫ a ≫ v) (by simp [hv])

/-- The values of a constant section. -/
theorem value_map_constant (v : A ⟶ V) (hv : v ≫ q = 𝟙 A) {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m')
    (x : S.obj m) (z : N.obj m') (h : p.app m' z =
      (hom p a q).app m' ((variablePower p a q).map φ ((constant p a v hv).app m x))) :
    value ((variablePower p a q).map φ ((constant p a v hv).app m x)) z h =
      v.app m' (a.app m' (p.app m' z)) := by
  refine (value_map φ _ z h).trans (congrArg (fun y => v.app m' (a.app m' y)) ?_)
  exact (fst_pullbackPoint (𝟙 S) p (S.map φ x) z _).trans h.symm

/-- **A power with constant exponent is constant**, with its constant sections, along homotopies
that are constant in the base of the values. -/
theorem exists_isPullback_constant (hN : IsConstantAlong p t) (ht : t ≫ a = fst _ _ ≫ b) :
    ∃ (P : SSet.{u}) (d : P ⟶ K) (J : variablePower d b q ⊗ Δ[1] ⟶ variablePower p a q),
      IsPullback J (hom d b q ▷ Δ[1]) (hom p a q) t ∧
        ∀ v hv, constant d b v hv ▷ Δ[1] ≫ J = t ≫ constant p a v hv := by
  obtain ⟨P, d, n, hn⟩ := hN
  let Q := variablePower d b q
  let r : Q ⊗ Δ[1] ⟶ K ⊗ Δ[1] := hom d b q ▷ Δ[1]
  let l : pullback (r ≫ t) p ⟶ P ⊗ Δ[1] := hn.lift (pullback.snd _ _) (pullback.fst _ _ ≫ r)
    (by rw [← pullback.condition, Category.assoc])
  have hl₁ : l ≫ n = pullback.snd _ _ := hn.lift_fst _ _ _
  have hl₂ : l ≫ d ▷ Δ[1] = pullback.fst _ _ ≫ r := hn.lift_snd _ _ _
  let e : pullback (r ≫ t) p ⟶ pullback (hom d b q) d :=
    pullback.lift (pullback.fst _ _ ≫ fst _ _) (l ≫ fst _ _) (by
      have := hl₂ =≫ fst _ _
      simpa [r] using this.symm)
  have he₁ : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ fst _ _ := pullback.lift_fst _ _ _
  have he₂ : e ≫ pullback.snd _ _ = l ≫ fst _ _ := pullback.lift_snd _ _ _
  let J : Q ⊗ Δ[1] ⟶ variablePower p a q := lift (r ≫ t) (e ≫ ev d b q) (by
    rw [Category.assoc, ev_comp, reassoc_of% he₁, Category.assoc, ht, whiskerRight_fst_assoc])
  have hn' := fun m : SimplexCategoryᵒᵖ => (Types.isPullback_iff _ _ _ _).1
    (hn.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj m))
  have hP : ∀ {m : SimplexCategoryᵒᵖ} (v : P.obj m) (y : K.obj m) (θ : (Δ[1] : SSet.{u}).obj m),
      d.app m v = y → p.app m (n.app m (v, θ)) = t.app m (y, θ) := by
    rintro m v _ θ rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hn.w m)
      ((v, θ) : (P ⊗ Δ[1] : SSet.{u}).obj m)
  -- the values of the map
  have hJ : ∀ {m : SimplexCategoryᵒᵖ} (x : Q.obj m) (θ : (Δ[1] : SSet.{u}).obj m) (v : P.obj m)
      (hv : d.app m v = (hom d b q).app m x),
      value (J.app m (x, θ)) (n.app m (v, θ)) (hP v _ θ hv) = value x v hv := by
    intro m x θ v hv
    refine (value_lift _ _ _ _ _ _).trans ?_
    let w := pullbackPoint (r ≫ t) p ((x, θ) : (Q ⊗ Δ[1] : SSet.{u}).obj m) (n.app m (v, θ))
      (hP v _ θ hv)
    have hw₁ : (pullback.fst (r ≫ t) p).app m w = (x, θ) := fst_pullbackPoint _ _ _ _ _
    have hw₂ : (pullback.snd (r ≫ t) p).app m w = n.app m (v, θ) := snd_pullbackPoint _ _ _ _ _
    have hw : l.app m w = (v, θ) := by
      refine (hn' m).2.1 _ _ ⟨?_, ?_⟩
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ m) w).trans hw₂
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₂ m) w).trans
          ((congrArg (r.app m) hw₁).trans ?_)
        exact Prod.ext hv.symm rfl
    exact PowerSimplex.value_congr (p := d) (a := b) (q := q)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app he₁ m) w).trans (congrArg Prod.fst hw₁)) rfl
      ((ConcreteCategory.congr_hom (NatTrans.congr_app he₂ m) w).trans (congrArg Prod.fst hw)) _ _
  refine ⟨P, d, J, IsPullback.of_forall_isPullback_app fun m =>
    (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩, fun v hv => ?_⟩
  · rintro ⟨x, θ⟩ ⟨x', θ'⟩ ⟨h, h'⟩
    obtain rfl : θ = θ' := congrArg Prod.snd h'
    have hx : (hom d b q).app m x = (hom d b q).app m x' := congrArg Prod.fst h'
    refine Prod.ext (ext_of hx fun {m'} φ z hz hz' => ?_) rfl
    refine (hJ (Q.map φ x) ((Δ[1] : SSet.{u}).map φ θ) z hz).symm.trans
      (Eq.trans ?_ (hJ (Q.map φ x') ((Δ[1] : SSet.{u}).map φ θ) z hz'))
    refine value_congr ?_ _ _ _
    exact (NatTrans.naturality_apply J φ ((x, θ) : (Q ⊗ Δ[1] : SSet.{u}).obj m)).trans
      ((congrArg ((variablePower p a q).map φ) h).trans
        (NatTrans.naturality_apply J φ ((x', θ) : (Q ⊗ Δ[1] : SSet.{u}).obj m)).symm)
  · rintro w ⟨y, θ⟩ h
    have hb : ∀ {m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (v : P.obj m'), d.app m' v = K.map φ y →
        p.app m' (n.app m' (v, (Δ[1] : SSet.{u}).map φ θ)) = S.map φ ((hom p a q).app m w) :=
      fun φ v hv => (hP v _ _ hv).trans ((NatTrans.naturality_apply t φ
        ((y, θ) : (K ⊗ Δ[1] : SSet.{u}).obj m)).trans (congrArg (S.map φ) h.symm))
    let x : PowerSimplex d b q m :=
      { base := y
        value := fun {m'} φ v hv => PowerSimplex.value (p := p) (a := a) (q := q) w φ
          (n.app m' (v, (Δ[1] : SSet.{u}).map φ θ)) (hb φ v hv)
        app_value := fun {m'} φ v hv => by
          refine (PowerSimplex.app_value (p := p) (a := a) (q := q) w _ _ _).trans ?_
          refine (congrArg (a.app m') (hP v _ _ rfl)).trans ?_
          exact ConcreteCategory.congr_hom (NatTrans.congr_app ht m')
            ((d.app m' v, (Δ[1] : SSet.{u}).map φ θ) : (K ⊗ Δ[1] : SSet.{u}).obj m')
        map_value := fun {m' m''} φ ψ v hv hv' => by
          have e : N.map ψ (n.app m' (v, (Δ[1] : SSet.{u}).map φ θ)) =
              n.app m'' (P.map ψ v, (Δ[1] : SSet.{u}).map (φ ≫ ψ) θ) := by
            refine (NatTrans.naturality_apply n ψ ((v, (Δ[1] : SSet.{u}).map φ θ) :
              (P ⊗ Δ[1] : SSet.{u}).obj m')).symm.trans (congrArg (n.app m'') (Prod.ext rfl ?_))
            exact (Functor.map_comp_apply (Δ[1] : SSet.{u}) φ ψ θ).symm
          refine (PowerSimplex.map_value (p := p) (a := a) (q := q) w φ ψ _ _ ?_).trans
            (PowerSimplex.value_congr (p := p) (a := a) (q := q) rfl rfl e _ _)
          rw [e]
          exact hb (φ ≫ ψ) _ hv' }
    have hx : J.app m (x, θ) = w := by
      refine ext_of h.symm fun {m'} φ z hz hz' => ?_
      obtain ⟨⟨v, θ'⟩, hv, hv'⟩ := (hn' m').2.2 z (K.map φ y, (Δ[1] : SSet.{u}).map φ θ)
        (hz.trans (NatTrans.naturality_apply t φ ((y, θ) : (K ⊗ Δ[1] : SSet.{u}).obj m)).symm)
      obtain rfl : θ' = (Δ[1] : SSet.{u}).map φ θ := congrArg Prod.snd hv'
      have hv'' : d.app m' v = K.map φ y := congrArg Prod.fst hv'
      subst hv
      have eJ : (variablePower p a q).map φ (J.app m (x, θ)) =
          J.app m' (Q.map φ x, (Δ[1] : SSet.{u}).map φ θ) :=
        (NatTrans.naturality_apply J φ ((x, θ) : (Q ⊗ Δ[1] : SSet.{u}).obj m)).symm
      refine (value_congr eJ _ hz (hP v _ _ hv'')).trans ((hJ _ _ v hv'').trans ?_)
      exact (value_map φ x v hv'').trans (value_map φ w _ hz').symm
    exact ⟨(x, θ), hx, rfl⟩
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)
    obtain ⟨y, θ⟩ := w
    let x : Q.obj m := (constant d b v hv).app m y
    refine ext_of (x := J.app m (x, θ)) (y := (constant p a v hv).app m (t.app m (y, θ))) rfl
      fun {m'} φ z hz hz' => ?_
    obtain ⟨⟨c, θ'⟩, hc, hc'⟩ := (hn' m').2.2 z (K.map φ y, (Δ[1] : SSet.{u}).map φ θ)
      (hz.trans (NatTrans.naturality_apply t φ ((y, θ) : (K ⊗ Δ[1] : SSet.{u}).obj m)).symm)
    obtain rfl : θ' = (Δ[1] : SSet.{u}).map φ θ := congrArg Prod.snd hc'
    have hc'' : d.app m' c = K.map φ y := congrArg Prod.fst hc'
    subst hc
    have eJ : (variablePower p a q).map φ (J.app m (x, θ)) =
        J.app m' (Q.map φ x, (Δ[1] : SSet.{u}).map φ θ) :=
      (NatTrans.naturality_apply J φ ((x, θ) : (Q ⊗ Δ[1] : SSet.{u}).obj m)).symm
    refine (value_congr eJ _ hz (hP c _ _ hc'')).trans ((hJ _ _ c hc'').trans ?_)
    refine (value_map_constant v hv φ y c hc'').trans (Eq.trans ?_
      (value_map_constant v hv φ (t.app m (y, θ)) _ hz').symm)
    refine congrArg (v.app m') (Eq.symm ?_)
    refine (congrArg (a.app m') (hP c _ _ rfl)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ht m')
      ((d.app m' c, (Δ[1] : SSet.{u}).map φ θ) : (K ⊗ Δ[1] : SSet.{u}).obj m')

/-- **A power with constant exponent is constant**, along homotopies that are constant in the base
of the values. -/
theorem isConstantAlong (hN : IsConstantAlong p t) (ht : t ≫ a = fst _ _ ≫ b) :
    IsConstantAlong (hom p a q) t :=
  let ⟨_, d, J, hJ, _⟩ := exists_isPullback_constant hN ht
  ⟨_, hom d b q, J, hJ⟩

end SatakeTheory.variablePower

end
