import Canon.Models.NerveFiberConeSpace

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C]

section ConeLegs

variable {K : SSet.{u}} {p : K ⟶ nerve C}

/-- At the diagram end `1` the legs are the diagram. -/
theorem coneSimplexLegs_app_one (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (coneSimplexLegs d).app _ (((Δ[1] : SSet.{u}).σ 0 v₁, (k, t₁)) :
      ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) = p.app _ k := by
  rw [← const_app_one v₁ t₁]
  exact congrArg (fun G => G.app _ ((t₁, (k, t₁)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (coneSimplexLegs_face_one_eq d)

/-- At the apex end `0` the legs are the identity of the apex. -/
theorem coneSimplexLegs_app_zero (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (coneSimplexLegs d).app _ (((Δ[1] : SSet.{u}).σ 0 v₀, (k, t₁)) :
      ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) = (nerve C).σ 0 (coneApex d) := by
  rw [← const_app_one v₀ t₁]
  refine (congrArg (fun G => G.app _ ((t₁, (k, t₁)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (coneSimplexLegs_face_zero_eq d)).trans ?_
  have ht : stdSimplex.objEquiv t₁.{u} = SimplexCategory.σ 0 := by
    ext j
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  show (nerve C).map (stdSimplex.objEquiv t₁.{u}).op _ = _
  rw [ht]
  rfl

/-- The image of `triOne k` (`(0, k₀) → (0, k₁) → (1, k₁)`) under the legs of a cone. -/
abbrev coneTriOne (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) : (nerve C) _⦋2⦌ :=
  (coneSimplexLegs d).app _ (triOne k)

/-- The image of `triTwo k` (`(0, k₀) → (1, k₀) → (1, k₁)`) under the legs of a cone. -/
abbrev coneTriTwo (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) : (nerve C) _⦋2⦌ :=
  (coneSimplexLegs d).app _ (triTwo k)

/-- The face `d₂` of `coneTriOne d k` is the identity of the apex. -/
theorem coneTriOne_δ₂ (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 2 (coneTriOne d k) = (nerve C).σ 0 (coneApex d) :=
  (δ_app _ 2 _).trans ((congrArg ((coneSimplexLegs d).app _) (triOne_δ₂ k)).trans
    (coneSimplexLegs_app_zero d k))

/-- The two triangles share their face `d₁`. -/
theorem coneTriOne_δ₁ (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 1 (coneTriOne d k) = (nerve C).δ 1 (coneTriTwo d k) := by
  rw [δ_app, δ_app, triOne_δ₁, triTwo_δ₁]

/-- The face `d₀` of `coneTriTwo d k` is the diagram edge. -/
theorem coneTriTwo_δ₀ (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 0 (coneTriTwo d k) = p.app _ k :=
  (δ_app _ 0 _).trans ((congrArg ((coneSimplexLegs d).app _) (triTwo_δ₀ k)).trans
    (coneSimplexLegs_app_one d k))

/-- The face `d₀` of `coneTriOne d k` is the leg at the target of `k`. -/
theorem coneTriOne_δ₀ (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 0 (coneTriOne d k) =
      (coneSimplexLegs d).app _ ((ι₁, (K.σ 0 (K.δ 0 k), t₁)) :
        ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) :=
  (δ_app _ 0 _).trans (congrArg _ (triOne_δ₀ k))

/-- The first vertex of `coneTriTwo d k` is the apex. -/
theorem coneTri_apex (d : (coneSpace p) _⦋0⦌) (k : K _⦋1⦌) :
    (nerve C).δ 1 ((nerve C).δ 1 (coneTriTwo d k)) = coneApex d := by
  rw [← coneTriOne_δ₁, δδ_swap 1 1 1 2 (by ext i; fin_cases i; rfl), coneTriOne_δ₂, δ_σ_zero]

variable {a b : C} {g : a ⟶ b}

/-- The last vertex of `coneTriTwo d k` is the target of `k`. -/
theorem coneTri_base (d : (coneSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).δ 0 ((nerve C).δ 1 (coneTriTwo d k)) = nerveEquiv.symm b := by
  rw [δδ_swap 0 1 0 0 (by ext i; fin_cases i; rfl), coneTriTwo_δ₀, hk]
  exact (edgeOf g).tgt_eq

/-- The leg `apex ⟶ a` of a cone over an edge `k` of the diagram with image `g : a ⟶ b`. -/
def coneLegSrc (d : (coneSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).Edge (coneApex d) (nerveEquiv.symm a) :=
  Edge.mk ((nerve C).δ 2 (coneTriTwo d k))
    (by
      rw [δδ_swap 1 2 1 1 (by ext i; fin_cases i; rfl)]
      exact coneTri_apex d k)
    (by
      rw [δδ_swap 0 2 1 0 (by ext i; fin_cases i; rfl), coneTriTwo_δ₀, hk]
      exact (edgeOf g).src_eq)

/-- The leg `apex ⟶ b` at the target of `k`. -/
def coneLegTgt (d : (coneSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).Edge (coneApex d) (nerveEquiv.symm b) :=
  Edge.mk ((nerve C).δ 0 (coneTriOne d k))
    (by
      rw [δδ_swap 1 0 0 2 (by ext i; fin_cases i; rfl), coneTriOne_δ₂, δ_σ_zero])
    (by
      rw [δδ_swap 0 0 0 1 (by ext i; fin_cases i; rfl), coneTriOne_δ₁]
      exact coneTri_base d hk)

/-- The diagonal `apex ⟶ b` over `k`. -/
def coneDiag (d : (coneSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    (nerve C).Edge (coneApex d) (nerveEquiv.symm b) :=
  Edge.mk ((nerve C).δ 1 (coneTriTwo d k)) (coneTri_apex d k) (coneTri_base d hk)

/-- The leg at the source of `k` followed by `g` is the leg at the target of `k`. -/
theorem coneLeg_comm (d : (coneSpace p) _⦋0⦌) {k : K _⦋1⦌} (hk : p.app _ k = (edgeOf g).edge) :
    nerve.homEquiv (coneLegSrc d hk) ≫ g = nerve.homEquiv (coneLegTgt d hk) := by
  have h₁ := nerve.homEquiv_comp (Edge.CompStruct.mk (coneTriTwo d k)
    (e₀₁ := coneLegSrc d hk) (e₁₂ := edgeOf g) (e₀₂ := coneDiag d hk)
    rfl (by rw [coneTriTwo_δ₀, hk]) rfl)
  have h₂ := nerve.homEquiv_comp (Edge.CompStruct.mk (coneTriOne d k)
    (e₀₁ := Edge.id (coneApex d)) (e₁₂ := coneLegTgt d hk) (e₀₂ := coneDiag d hk)
    (coneTriOne_δ₂ d k) rfl (coneTriOne_δ₁ d k))
  rw [nerve.homEquiv_edgeMk] at h₁
  refine h₁.trans (h₂.symm.trans ?_)
  exact (congrArg (· ≫ nerve.homEquiv (coneLegTgt d hk)) (nerve.homEquiv_id _)).trans
    (Category.id_comp _)

end ConeLegs

section ConeOfVertex

variable {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- The cospan on the edge `0 ⟶ 2` of `Λ[2, 2]` is `f`. -/
theorem hornCospan_app_ι₀₂ :
    (hornCospan.{u} (edgeOf f) (edgeOf g)).app _ (SSet.yonedaEquiv horn₂₂.ι₀₂) =
      (edgeOf f).edge := by
  show SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ hornCospan.{u} (edgeOf f) (edgeOf g)) = _
  rw [show horn₂₂.ι₀₂ ≫ hornCospan.{u} (edgeOf f) (edgeOf g) =
      SSet.yonedaEquiv.symm (edgeOf f).edge from horn₂₂.isPushout.inl_desc _ _ _,
    Equiv.apply_symm_apply]

/-- The cospan on the edge `1 ⟶ 2` of `Λ[2, 2]` is `g`. -/
theorem hornCospan_app_ι₁₂ :
    (hornCospan.{u} (edgeOf f) (edgeOf g)).app _ (SSet.yonedaEquiv horn₂₂.ι₁₂) =
      (edgeOf g).edge := by
  show SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ hornCospan.{u} (edgeOf f) (edgeOf g)) = _
  rw [show horn₂₂.ι₁₂ ≫ hornCospan.{u} (edgeOf f) (edgeOf g) =
      SSet.yonedaEquiv.symm (edgeOf g).edge from horn₂₂.isPushout.inr_desc _ _ _,
    Equiv.apply_symm_apply]

/-- The two edges of `Λ[2, 2]` share their target. -/
theorem horn_δ_zero_ι₀₂_ι₁₂ : (Λ[2, 2] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₂.ι₀₂) =
    (Λ[2, 2] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₂.ι₁₂) :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- The pullback cone of `C` carried by a vertex `d` of the cone space of the cospan
`hornCospan f g` in `nerve C`: apex the apex of `d`, legs read off the legs of `d`. -/
def coneOfVertex (d : (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))) _⦋0⦌) :
    PullbackCone f g :=
  PullbackCone.mk (W := nerveEquiv (coneApex d))
    (nerve.homEquiv (coneLegSrc d hornCospan_app_ι₀₂))
    (nerve.homEquiv (coneLegSrc d hornCospan_app_ι₁₂))
    (by
      refine (coneLeg_comm d hornCospan_app_ι₀₂).trans
        (Eq.trans ?_ (coneLeg_comm d hornCospan_app_ι₁₂).symm)
      refine congrArg nerve.homEquiv (Edge.ext ?_)
      change (nerve C).δ 0 (coneTriOne d _) = (nerve C).δ 0 (coneTriOne d _)
      rw [coneTriOne_δ₀, coneTriOne_δ₀, horn_δ_zero_ι₀₂_ι₁₂])

end ConeOfVertex

end NerveFiberLegs
