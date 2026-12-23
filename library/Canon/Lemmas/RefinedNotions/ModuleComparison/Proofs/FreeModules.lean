import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopy
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.FreeModules
import Canon.Lemmas.RefinedNotions.ModuleComparison.Members
import Canon.Lemmas.RefinedNotions.ModuleComparison.ProjectionPairs
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.RestrictionUniversal
import Canon.Lemmas.RefinedNotions.ModuleComparison.RetractionSquare

/-!
# Free modules in a family

Let the objects of a family be turned into modules in its initial member by restriction.  The target
`y` of a coCartesian edge from a single object `x` of the initial member is free on `x`.  By the
projection formula the module of `y` is free as well: it is the tensor product of the algebra with
`x`.

## Main results

* `RefinedNotions.IsModuleComparison.exists_isUniversalArrow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

/-- A single object of the member at `s₀` is its own restriction. -/
theorem IsFibreRestriction.exists_isInvertibleEdge {X S : SSet.{u}} [Quasicategory S]
    {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌} {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})}
    {ρ : X ⊗ Δ[1] ⟶ X} (h : IsFibreRestriction p s₀ R ρ) (hp : IsCoCartesianFamily p)
    (hs₀ : ∀ f : S _⦋1⦌, S.δ 1 f = s₀ → S.δ 0 f = s₀ → f = S.σ 0 s₀)
    (x : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋0⦌) :
    ∃ (y : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋0⦌) (v : Edge x y),
      y.1 = R.app _ x.1.1 ∧ IsInvertibleEdge v := by
  have := quasicategory_tensor_NFin S
  have hq := (hp.2 s₀).isCoCartesianFibration
  have := hq.1
  have := hp.1.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre (familyFibreProj p s₀) (NFin.pt 1)
  have hx : p.app _ x.1.1 = (s₀, NFin.pt 1) := Prod.ext ((vertex_mem_fibre_iff _ _ _).1 x.1.2)
    ((vertex_mem_fibre_iff _ _ _).1 x.2)
  let c : X _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const x.1.1) (𝟙 Δ[1]) ≫ ρ)
  have hcp : p.app _ c = (S.σ 0 s₀, NFin.{u}.σ 0 (NFin.pt 1)) :=
    (h.app_component hs₀ (congrArg Prod.fst hx)).trans (congrArg ((S ⊗ NFin.{u}).σ 0) hx)
  let v : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋1⦌ :=
    ⟨⟨c, mem_fibre_of_app_eq (SimplexCategory.σ 0) (congrArg Prod.fst hcp)⟩,
      mem_fibre_of_app_eq (SimplexCategory.σ 0) (congrArg Prod.snd hcp)⟩
  have hv : IsInvertibleEdge (Edge.mk' v) := Straightening.isInvertibleEdge_fibre hq v
    (IsCoCartesianEdge.of_isPullback (isPullback_familyFibre p s₀)
      (isCoCartesianEdge_of_isInvertibleEdge hp.1.1 (Edge.mk' c) ((isInvertibleEdge_iff_edge _).1
        (IsCartesianEdge.isInvertibleEdge_of_degenerate hp.1.1 _ (h.isCartesianEdge _)
          (s := (s₀, NFin.pt 1)) hcp))))
  obtain ⟨u, hu⟩ := exists_isInvertibleEdge_symm hv
  refine ⟨_, Edge.mk u.edge (u.src_eq.trans (Subtype.ext (Subtype.ext ?_))) u.tgt_eq,
    Subtype.ext ?_, isInvertibleEdge_of_edge_eq (f := u) rfl hu⟩
  · exact (δ_zero_component ρ _).trans (congrArg (fun φ => φ.app _ x.1.1) h.target)
  · exact (δ_one_component ρ _).trans (congrArg (fun φ => φ.app _ x.1.1) h.start)

namespace IsModuleComparison

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {s₀ s : S _⦋0⦌}
  {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})} {ρ : X ⊗ Δ[1] ⟶ X}
  {U : S ⊗ NFin.{u} ⟶ X}
  {Φ : S ⟶ (InfinityCat.operadAlgebras (𝟙 NFin.{u}) (familyFibreProj p s₀) : SSet.{u})}
  {Ψ : X ⟶ commutativeModules (familyFibreProj p s₀)}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (h : IsModuleComparison p U (familyFibreProj p s₀) R Φ Ψ Γ) (hp : IsCoCartesianFamily p)
  (f : Edge s₀ s)
include h hp

/-- From a single object of the member at `s₀` there is a coCartesian edge over `f` to some `y`,
followed by the one from `y` to the object under its module. -/
theorem exists_edge_module {x : X _⦋0⦌} (hx : p.app _ x = (s₀, NFin.pt 1)) :
    ∃ t : X _⦋2⦌, X.δ 1 (X.δ 2 t) = x ∧ IsCoCartesianEdge p (X.δ 2 t) ∧
      IsCoCartesianEdge p (X.δ 1 t) ∧ X.δ 0 t = SSet.yonedaEquiv
        (lift (SSet.const (X.δ 0 (X.δ 2 t))) (𝟙 Δ[1]) ≫ atIdentity Γ) ∧
      p.app _ t = (S ⊗ NFin.{u}).σ 1 (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  obtain ⟨e, he₁, hpe, he⟩ := hp.1.2 x (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) (by
    rw [hx]
    exact congrArg₂ Prod.mk f.src_eq (δ_comp_σ_succ_apply 0 (NFin.pt 1)))
  obtain ⟨θ, hθ⟩ : ∃ θ, SSet.yonedaEquiv (lift (SSet.const (X.δ 0 e)) (𝟙 Δ[1]) ≫ atIdentity Γ) =
    θ := ⟨_, rfl⟩
  obtain ⟨t, ht₂, ht₀, htp⟩ := exists_triangle_over p e θ (by
      rw [← hθ, δ_one_component, h.ι₀_atIdentity]
      rfl)
    ((S ⊗ NFin.{u}).σ 1 (p.app _ e)) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans (by
      rw [← hθ, h.app_atIdentity, δ_naturality_apply]))
  exact ⟨t, ht₂.symm ▸ he₁, ht₂.symm ▸ he, IsCoCartesianEdge.long_of_triangle hp.1.1 t
    (ht₂.symm ▸ he) (ht₀ ▸ hθ ▸ h.isCoCartesianEdge_atIdentity _), by rw [ht₀, ht₂, hθ],
      htp.trans (by rw [hpe])⟩

variable (hρ : IsFibreRestriction p s₀ R ρ)
  (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
    IsCoCartesianEdge p e → IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e))
  {x : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋0⦌}
include hρ hRi

/-- **The module of a free object is free**: a coCartesian edge from a single object of the member
at `s₀` to the object under the module of `y` gives a universal arrow for forgetting the action. -/
theorem isUniversalArrow_forget
    (hs₀ : ∀ f : S _⦋1⦌, S.δ 1 f = s₀ → S.δ 0 f = s₀ → f = S.σ 0 s₀)
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (familyFibreProj p s₀))
    (hf : HasProjectionFormula p f.edge) {y : X _⦋0⦌} (hy : p.app _ y = (s, NFin.pt 1))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge p e)
    (hpe : p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)))
    (he₀ : X.δ 0 e = (ι₁ ≫ atIdentity Γ).app _ y) {m : (underlying
      (commutativeModulesOver.proj (familyFibreProj p s₀) (Φ.app _ s)) : SSet.{u}) _⦋0⦌}
    (hm : m.1.1 = Ψ.app _ y)
    (a : Edge x ((moduleForget (familyFibreProj p s₀) (Φ.app _ s)).app _ m))
    (ha : a.edge.1 = R.app _ e) :
    IsUniversalArrow (moduleForget (familyFibreProj p s₀) (Φ.app _ s)) a := by
  have := hp.2 s₀
  obtain ⟨w, hw⟩ := h.exists_retraction hp.1.1 hy
  obtain ⟨b, hb, hbp, hb₁, hb₀, hbv⟩ := hw (FinPtd.rho 2 1) (by simp [FinPtd.rho])
  obtain ⟨d, hd, hdp, hd₁, -, hdv⟩ := hw (FinPtd.fold 2) rfl
  rw [← f.tgt_eq] at hbp hdp
  obtain ⟨z, hzp, ⟨b₀, a₀, r₀, hz₀, hr₀, hr₀p, hb₀', hb₀p, ha₀, ha₀p⟩, ⟨a₁, hz₁, ha₁, ha₁p⟩,
    a', r, hz, hr, hrp, ha', hap⟩ :=
      hf hb hbp he hpe (he₀.trans hb₀.symm) hd hdp (hd₁.trans hb₁.symm)
  have hR {m : ℕ} (c : X _⦋m⦌) : (familyFibreProj p s₀).app _ (R.app _ c) = (p.app _ c).2 :=
    congrArg (fun φ => φ.app _ c) hρ.comp_proj
  have hRc {c : X _⦋1⦌} {α} (hc : IsCoCartesianEdge p c)
      (hcp : p.app _ c = (S.σ 0 (S.δ 1 f.edge), α)) :
      IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ c) :=
    hρ.isCoCartesianEdge_app hp.1.1 hs₀ hc
      ((congrArg Prod.fst hcp).trans (congrArg (S.σ 0) f.src_eq))
  have hmσ : (commutativeModules.toFinPointed (familyFibreProj p s₀)).app _
      ((commutativeModules (familyFibreProj p s₀)).σ 0 m.1.1) = NFin.{u}.σ 0 (NFin.pt 1) :=
    (σ_naturality_apply _ 0 _).trans (congrArg (NFin.{u}.σ 0) ((vertex_mem_fibre_iff _ _ _).1 m.2))
  rw [← hm] at hbv hdv
  refine isUniversalArrow_moduleForget hq a
    (s := retractionSquare (FinPtd.rho 2 1) (by simp [FinPtd.rho]))
    (t := retractionSquare (FinPtd.fold 2) rfl)
    ((δ_one_retractionSquare _ _).trans (δ_one_retractionSquare _ _).symm)
    (target_retractionSquare _ _) (target_retractionSquare _ _)
    (δ_zero_retractionSquare _ _) (δ_zero_retractionSquare _ _)
    (hmσ.trans (source_retractionSquare _ _).symm) (hmσ.trans (source_retractionSquare _ _).symm)
    (v := R.app _ z) ((hR z).trans (congrArg Prod.snd hzp))
    ⟨R.app _ b₀, R.app _ a₀, _, _, (Edge.mk' r₀).map R, hz₀.map R,
      hρ.isInvertibleEdge_app hp.1.1 _ hr₀ (congrArg Prod.snd hr₀p), hRc ha₀ ha₀p,
      hRi _ _ (congrArg Prod.fst hb₀p) ((congrArg (fun c => NFin.IsInertEdge c.2) hb₀p).mpr
        (NFin.isInertEdge_rho 2 0)) hb₀', (hR _).trans (congrArg Prod.snd hb₀p)⟩
    ⟨R.app _ a₁, ?_, hRc ha₁ ha₁p, (hR _).trans (congrArg Prod.snd ha₁p)⟩
    ⟨R.app _ a', _, _, (Edge.mk' r).map R, ?_,
      hρ.isInvertibleEdge_app hp.1.1 _ hr (congrArg Prod.snd hrp), hRc ha' hap⟩
  · rw [← hbv, ha]
    exact hz₁.map R
  · rw [← hdv]
    exact hz.map R

variable {K : (fibre p (s, NFin.pt 1) : SSet.{u}) ⟶
    (underlying (commutativeModulesOver.proj (familyFibreProj p s₀) (Φ.app _ s)) : SSet.{u})}
  (hK : K ≫ (underlying _).ι ≫ (commutativeModulesOver (familyFibreProj p s₀) _).ι =
    (fibre p (s, NFin.pt 1)).ι ≫ Ψ) (hs₀ : IsStronglyInitial s₀)
include hK hs₀

/-- The object `y` is free on `x` for the object under its module. -/
theorem isUniversalArrow_underlying {y : (fibre p (s, NFin.pt 1) : SSet.{u}) _⦋0⦌} {t : X _⦋2⦌}
    (ht : p.app _ t = (S ⊗ NFin.{u}).σ 1 (f.edge, NFin.{u}.σ 0 (NFin.pt 1)))
    (he : IsCoCartesianEdge p (X.δ 2 t)) (hy : X.δ 0 (X.δ 2 t) = y.1) (ht₀ : X.δ 0 t =
      SSet.yonedaEquiv (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ atIdentity Γ))
    (a : Edge x ((moduleForget (familyFibreProj p s₀) (Φ.app _ s)).app _ (K.app _ y)))
    (ha : a.edge.1 = R.app _ (X.δ 1 t)) :
    IsUniversalArrow (K ≫ moduleForget (familyFibreProj p s₀) (Φ.app _ s)) (d := y) a := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  have hsm := hp.2 s₀
  have := hsm.isCoCartesianFibration.1
  have := quasicategory_fibre p (s, NFin.pt 1)
  have := quasicategory_fibre (familyFibreProj p s₀) (NFin.pt 1)
  have hR {m : ℕ} (c : X _⦋m⦌) : (familyFibreProj p s₀).app _ (R.app _ c) = (p.app _ c).2 :=
    congrArg (fun φ => φ.app _ c) hρ.comp_proj
  obtain ⟨G, hG⟩ := hρ.exists_fibre s (NFin.pt 1)
  obtain ⟨H, hH₀, hH₁, hHi, hH⟩ := h.exists_underlying_member hsm.isCoCartesianFibration
    hρ.comp_proj hRi hK hG
  have htp (i : Fin 3) (hi : i = 1 ∨ i = 2) :
      p.app _ (X.δ i t) = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) := by
    rw [δ_naturality_apply, ht]
    obtain rfl | rfl := hi
    exacts [δ_comp_σ_self_apply 1 _, δ_comp_σ_succ_apply 1 _]
  let T : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋2⦌ := ⟨R.app _ t,
    mem_fibre_of_app_eq (SimplexCategory.σ 1 ≫ SimplexCategory.σ 0) ((hR t).trans
      ((congrArg Prod.snd ht).trans (NFin.{u}.map_comp_apply _ _ _).symm))⟩
  have ha' : (underlying (familyFibreProj p s₀) : SSet.{u}).δ 1 T = a.edge :=
    Subtype.ext ((δ_naturality_apply R 1 t).symm.trans ha.symm)
  let b : Edge x (G.app _ y) := Edge.mk ((underlying (familyFibreProj p s₀) : SSet.{u}).δ 2 T)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl T).trans
      ((congrArg _ ha').trans a.src_eq))
    (Subtype.ext (((δ_naturality_apply R 0 _).trans
      (congrArg _ (δ_naturality_apply R 2 t))).symm.trans
        ((congrArg (R.app _) hy).trans (congrArg (fun φ => φ.app _ y) hG).symm)))
  have hb : IsUniversalArrow G b := hρ.isUniversalArrow hp.1.1 hs₀ hG b he hy
      ((congrArg (fun c => S.δ 1 c.1) (htp 2 (.inr rfl))).trans f.src_eq)
      (congrArg Prod.snd (htp 2 (.inr rfl))) (δ_naturality_apply R 2 t).symm
  refine IsUniversalArrow.comp_component hH₀ hH₁ hHi hb (Edge.CompStruct.mk T rfl ?_ ha')
  refine Subtype.ext ((δ_naturality_apply R 0 t).symm.trans ((congrArg (R.app _) ht₀).trans ?_))
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)
    (underlying (familyFibreProj p s₀)).ι)
  rw [Category.assoc, hH, lift_whiskerRight_assoc, const_comp, ← Category.assoc,
    SSet.yonedaEquiv_comp]
  rfl

/-- **Free objects have free modules**: every single object of the member at `s₀` has a universal
arrow to an object `d` over `s`, and this arrow is universal for the module of `d` too. -/
theorem exists_isUniversalArrow
    (hs₀' : ∀ f : S _⦋1⦌, S.δ 1 f = s₀ → S.δ 0 f = s₀ → f = S.σ 0 s₀)
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (familyFibreProj p s₀))
    (hf : HasProjectionFormula p f.edge) (x : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋0⦌) :
    ∃ (d : (fibre p (s, NFin.pt 1) : SSet.{u}) _⦋0⦌)
      (e : Edge x ((K ≫ moduleForget (familyFibreProj p s₀) (Φ.app _ s)).app _ d)),
      IsUniversalArrow (K ≫ moduleForget (familyFibreProj p s₀) (Φ.app _ s)) e ∧
        IsUniversalArrow (moduleForget (familyFibreProj p s₀) (Φ.app _ s)) (d := K.app _ d) e := by
  obtain ⟨t, ht₁, ht₂, ht, ht₀, htp⟩ := h.exists_edge_module hp f (x := x.1.1) (Prod.ext
    ((vertex_mem_fibre_iff _ _ _).1 x.1.2) ((vertex_mem_fibre_iff _ _ _).1 x.2))
  obtain ⟨x', u, hx', hu⟩ := hρ.exists_isInvertibleEdge hp hs₀' x
  have := hp.1.1
  have := (hp.2 s₀).isCoCartesianFibration.1
  have := quasicategory_tensor_NFin S
  have := quasicategory_fibre p (s, NFin.pt 1)
  have := quasicategory_fibre (familyFibreProj p s₀) (NFin.pt 1)
  have := commutativeModules.quasicategory_underlying (familyFibreProj p s₀) (Φ.app _ s)
  have hpe : p.app _ (X.δ 1 t) = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) := by
    rw [δ_naturality_apply, htp]
    exact δ_comp_σ_self_apply 1 _
  have hy : p.app _ (X.δ 0 (X.δ 2 t)) = (s, NFin.pt 1) := by
    rw [δ_naturality_apply, δ_naturality_apply, htp]
    refine (congrArg _ (δ_comp_σ_succ_apply 1 _)).trans ?_
    exact congrArg₂ Prod.mk f.tgt_eq (δ_comp_σ_self_apply 0 (NFin.pt 1))
  have he₀ : X.δ 0 (X.δ 1 t) = (ι₁ ≫ atIdentity Γ).app _ (X.δ 0 (X.δ 2 t)) :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl t).trans
      ((congrArg (X.δ 0) ht₀).trans (δ_zero_component _ _))
  let y : (fibre p (s, NFin.pt 1) : SSet.{u}) _⦋0⦌ :=
    ⟨X.δ 0 (X.δ 2 t), (vertex_mem_fibre_iff _ _ _).2 hy⟩
  have hm : (K.app _ y).1.1 = Ψ.app _ y.1 := congrArg (fun φ => φ.app _ y) hK
  let E : (underlying (familyFibreProj p s₀) : SSet.{u}) _⦋1⦌ := ⟨R.app _ (X.δ 1 t),
    mem_fibre_of_app_eq (SimplexCategory.σ 0)
      ((congrArg (fun φ => φ.app _ (X.δ 1 t)) hρ.comp_proj).trans (congrArg Prod.snd hpe))⟩
  let a : Edge x' ((moduleForget (familyFibreProj p s₀) (Φ.app _ s)).app _ (K.app _ y)) :=
    Edge.mk E
      (Subtype.ext ((δ_naturality_apply R 1 _).symm.trans ((congrArg (R.app _)
        ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t).symm.trans ht₁)).trans
          hx'.symm)))
      (Subtype.ext ((δ_naturality_apply R 0 _).symm.trans ((congrArg (R.app _) he₀).trans
        ((congrArg (fun φ => φ.app _ y.1) h.ι₁_atIdentity_comp).trans
          (congrArg ((commutativeModules.forget _).app _) hm.symm)))))
  have h₁ := h.isUniversalArrow_forget hp f hρ hRi hs₀' hq hf hy ht hpe he₀ hm a rfl
  have h₂ := h.isUniversalArrow_underlying hp f hρ hRi hK hs₀ (y := y) htp ht₂ rfl ht₀ a rfl
  have := (isInvertibleEdge_iff_isIso_class u).1 hu
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (underlying (familyFibreProj p s₀) : SSet.{u}))
    (Truncated.HomotopyCategory.homMk u.toTruncated ≫
      Truncated.HomotopyCategory.homMk a.toTruncated)
  exact ⟨y, e, h₂.precomp_of_isIso u he.symm, h₁.precomp_of_isIso u he.symm⟩

end IsModuleComparison

end RefinedNotions
