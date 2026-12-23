/-
Uniqueness of the cotangent bundle of a group with one copy of the group acting through an
involution.
-/
import Canon.Lemmas.StatementNotions.CotangentExchange

/-!
# The twisted cotangent bundle is unique

In `T*G`, with one copy of `G` acting through an involution, the left and the right copy play the
same role, and so do the copy that acts through the involution and the other one.

## Main results

* `StatementNotions.IsCotangentThrough.exists_trivialization`: any copy may be the left one, and any
  copy may act through the involution.
* `StatementNotions.IsCotangentThrough.exists_algEquiv`: uniqueness up to isomorphism.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup HamiltonianAlgebra
open FurtherTheory.GinzburgKazhdan GarsideBaxter.MooreTachikawa

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} {θ : G.functions →ₐc[ℂ] G.functions}

/-- A trivialisation of the cotangent bundle composed with an isomorphism. -/
theorem isCotangentTrivialization_trans
    {T T' : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (h : T.IsCotangentTrivialization e)
    (f : T.carrier ≃ₐ[ℂ] T'.carrier)
    (hf : ∀ a b, f (T.poisson.bracket a b) = T'.poisson.bracket (f a) (f b))
    (hl : ∀ (g : G.Point) x, f ((T.action (.inl ())).act g x) = (T'.action (.inl ())).act g (f x))
    (hr : ∀ (g : G.Point) x, f ((T.action (.inr ())).act g x) = (T'.action (.inr ())).act g (f x))
    (hlc : ∀ ξ : G.LieAlg, f ((T.action (.inl ())).comoment ξ) = (T'.action (.inl ())).comoment ξ)
    (hrc : ∀ ξ : G.LieAlg, f ((T.action (.inr ())).comoment ξ) = (T'.action (.inr ())).comoment ξ) :
    T'.IsCotangentTrivialization (e.trans f) where
  bracket_base a b := (hf _ _).symm.trans ((congrArg f (h.bracket_base a b)).trans (map_zero f))
  bracket_fibre_base η b :=
    (hf _ _).symm.trans ((congrArg f (h.bracket_fibre_base η b)).trans (map_neg f _))
  bracket_fibre η η' :=
    (hf _ _).symm.trans ((congrArg f (h.bracket_fibre η η')).trans (map_neg f _))
  act_left_base g a := (hl g _).symm.trans (congrArg f (h.act_left_base g a))
  act_left_fibre g η := (hl g _).symm.trans (congrArg f (h.act_left_fibre g η))
  act_right_base g a := (hr g _).symm.trans (congrArg f (h.act_right_base g a))
  act_right_fibre g η := (hr g _).symm.trans (congrArg f (h.act_right_fibre g η))
  comoment_left g ξ := by
    refine Eq.trans (congrArg (restrictFibre g) ?_) (h.comoment_left g ξ)
    show e.symm (f.symm ((T'.action (.inl ())).comoment ξ)) = e.symm _
    rw [← hlc, f.symm_apply_apply]
  comoment_right η := (hrc η).symm.trans ((congrArg f (h.comoment_right η)).trans (map_neg f _))

/-- The point `(θ(g)⁻¹, -(Ad*_g ν) ∘ θ)` of `T*G`, as an evaluation of functions. -/
def exchangeEval (θ : G.functions →ₐc[ℂ] G.functions) (g : G.Point) (ν : Module.Dual ℂ G.LieAlg) :
    G.CotangentFunctions →ₐ[ℂ] ℂ :=
  cotangentEval (pointInv (g.comp (θ : G.functions →ₐ[ℂ] G.functions)))
    (-(ν ∘ₗ PointDerivation.adjoint (pointInv g) ∘ₗ (PointDerivation.map θ).toLinearMap))

variable {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
  {σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)}

/-- The trivialisation `e` shows that `X` with the symmetry `σ` is `T*G`, the copy `i` acting
through `θ` and the copies being labelled by `u`. -/
def IsTrivialization (θ : G.functions →ₐc[ℂ] G.functions) (X : HamiltonianAlgebra fun _ : Fin 2 ↦ G)
    (σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)) (i : Fin 2) (u : Unit ⊕ Unit ≃ Fin 2)
    (e : G.CotangentFunctions ≃ₐ[ℂ] X.carrier) : Prop :=
  ((actThrough θ X i).reindex u).split.IsCotangentTrivialization e ∧
    ∀ g ν x, cotangentEval g ν (e.symm (σ (Equiv.swap 0 1) (e x))) = exchangeEval θ g ν x

/-- Exchanging the copies with the symmetry. -/
theorem IsTrivialization.symmetry (hσ : IsSymmetry X σ) {i : Fin 2} {u : Unit ⊕ Unit ≃ Fin 2}
    {e : G.CotangentFunctions ≃ₐ[ℂ] X.carrier} (h : IsTrivialization θ X σ i u e) :
    IsTrivialization θ X σ (Equiv.swap 0 1 i) (u.trans (Equiv.swap 0 1))
      (e.trans (σ (Equiv.swap 0 1))) := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let κ : X.carrier ≃ₐ[ℂ] X.carrier := σ s
  have hsne : ∀ j k : Fin 2, j ≠ k → s j ≠ s k := fun j k hjk ↦ s.injective.ne hjk
  have hact : ∀ j (g : G.Point) (x : X.carrier), κ (((actThrough θ X i).action j).act g x) =
      ((actThrough θ X (s i)).action (s j)).act g (κ x) := fun j g x ↦ by
    by_cases hj : j = i
    · subst hj
      exact (congrArg κ (DFunLike.congr_fun (act_actThrough_self θ X j g) x)).trans
        ((hσ.2.1 s j _ x).trans (DFunLike.congr_fun (act_actThrough_self θ X (s j) g) (κ x)).symm)
    · exact (congrArg κ (DFunLike.congr_fun (act_actThrough_of_ne θ X i hj g) x)).trans
        ((hσ.2.1 s j g x).trans
          (DFunLike.congr_fun (act_actThrough_of_ne θ X (s i) (hsne j i hj) g) (κ x)).symm)
  have hcom : ∀ j (ξ : G.LieAlg), κ (((actThrough θ X i).action j).comoment ξ) =
      ((actThrough θ X (s i)).action (s j)).comoment ξ := fun j ξ ↦ by
    by_cases hj : j = i
    · subst hj
      exact (congrArg κ (comoment_actThrough_self θ X j ξ)).trans
        ((hσ.2.2 s j _).trans (comoment_actThrough_self θ X (s j) ξ).symm)
    · exact (congrArg κ (comoment_actThrough_of_ne θ X i hj ξ)).trans
        ((hσ.2.2 s j ξ).trans (comoment_actThrough_of_ne θ X (s i) (hsne j i hj) ξ).symm)
  refine ⟨isCotangentTrivialization_trans
    (T' := ((actThrough θ X (s i)).reindex (u.trans s)).split) h.1 κ (hσ.1 s) (hact _) (hact _)
      (hcom _) (hcom _), fun g ν x ↦ Eq.trans (congrArg (cotangentEval g ν) ?_) (h.2 g ν x)⟩
  show e.symm (κ.symm (κ (κ (e x)))) = e.symm (κ (e x))
  rw [κ.symm_apply_apply]

/-- Exchanging the left and the right copy with the inversion of the group. -/
theorem IsTrivialization.inversion [Algebra.Smooth ℂ G.functions] (hθ : Function.Involutive θ)
    {i : Fin 2} {u : Unit ⊕ Unit ≃ Fin 2} {e : G.CotangentFunctions ≃ₐ[ℂ] X.carrier}
    (h : IsTrivialization θ X σ i u e) :
    ∃ e', IsTrivialization θ X σ i ((Equiv.sumComm Unit Unit).trans u) e' := by
  obtain ⟨ι₀, -, hbr, hL, hR, hLc, hRc, hval⟩ :=
    exists_exchange (θ := BialgHom.id ℂ G.functions) (fun _ ↦ rfl) h.1
  let ι : X.carrier ≃ₐ[ℂ] X.carrier := ι₀
  let κ : X.carrier ≃ₐ[ℂ] X.carrier := σ (Equiv.swap 0 1)
  refine ⟨e.trans ι, isCotangentTrivialization_trans
    (T' := ((actThrough θ X i).reindex ((Equiv.sumComm Unit Unit).trans u)).split) h.1 ι hbr
      hL hR hLc hRc, fun g ν x ↦ Eq.trans (congrArg (cotangentEval g ν) ?_) (h.2 g ν x)⟩
  show e.symm (ι.symm (κ (ι (e x)))) = e.symm (κ (e x))
  have hinv : ∀ g : G.Point, pointInv (pointInv g) = g := fun g ↦
    congrArg ofConv (inv_inv (toConv g))
  have hκ : ∀ g ν y, cotangentEval g ν (e.symm (κ y)) = exchangeEval θ g ν (e.symm y) :=
    fun g ν y ↦ by rw [← h.2, e.apply_symm_apply]
  have hι : ∀ g ν y, cotangentEval g ν (e.symm (ι y)) =
      cotangentEval (pointInv g) (-(ν ∘ₗ PointDerivation.adjoint (pointInv g))) (e.symm y) := hval
  refine congrArg e.symm (ι.symm_apply_eq.2 (e.symm.injective (ext_cotangentEval fun g ν ↦ ?_)))
  have ht : ((g.comp (θ : G.functions →ₐ[ℂ] G.functions)).comp
      (θ : G.functions →ₐ[ℂ] G.functions)) = g := AlgHom.ext fun f ↦ congrArg g (hθ f)
  rw [hκ, hι, hκ, exchangeEval, hι, exchangeEval, e.symm_apply_apply, hinv, pointInv_comp, hinv]
  refine DFunLike.congr_fun (congrArg (cotangentEval _) (LinearMap.ext fun η ↦ ?_)) x
  have h3 := map_adjoint θ (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) η
  rw [ht] at h3
  exact congrArg (fun ζ ↦ - -ν (PointDerivation.adjoint (pointInv g) ζ)) h3

/-- Any copy may be the left one, and any copy may be the one that acts through the involution. -/
theorem IsCotangentThrough.exists_trivialization [Algebra.Smooth ℂ G.functions]
    (hσ : IsSymmetry X σ) (h : IsCotangentThrough θ X σ) (i : Fin 2) (u : Unit ⊕ Unit ≃ Fin 2) :
    ∃ e, IsTrivialization θ X σ i u e := by
  obtain ⟨hθ, i₀, u₀, e₀, h₀⟩ := h
  have hs : ∀ j k : Fin 2, j = k ∨ j = Equiv.swap 0 1 k := by decide
  have hu : ∀ v w : Unit ⊕ Unit ≃ Fin 2, v = w ∨ v = (Equiv.sumComm Unit Unit).trans w := by
    decide
  obtain ⟨v, e, h⟩ : ∃ v e, IsTrivialization θ X σ i v e := by
    rcases hs i i₀ with rfl | rfl
    · exact ⟨u₀, e₀, h₀⟩
    · exact ⟨_, _, IsTrivialization.symmetry hσ h₀⟩
  rcases hu u v with rfl | rfl
  · exact ⟨e, h⟩
  · exact h.inversion hθ

/-- Two trivialisations of cotangent bundles of `G` differ by an isomorphism. -/
theorem isomorphic_of_isCotangentTrivialization [Algebra.Smooth ℂ G.functions]
    {T T' : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} {e' : G.CotangentFunctions ≃ₐ[ℂ] T'.carrier}
    (h : T.IsCotangentTrivialization e) (h' : T'.IsCotangentTrivialization e') :
    (∀ a b, e' (e.symm (T.poisson.bracket a b)) =
      T'.poisson.bracket (e' (e.symm a)) (e' (e.symm b))) ∧
    (∀ (g : G.Point) a, e' (e.symm ((T.action (.inl ())).act g a)) =
      (T'.action (.inl ())).act g (e' (e.symm a))) ∧
    (∀ (g : G.Point) a, e' (e.symm ((T.action (.inr ())).act g a)) =
      (T'.action (.inr ())).act g (e' (e.symm a))) ∧
    (∀ ξ : G.LieAlg, e' (e.symm ((T.action (.inl ())).comoment ξ)) =
      (T'.action (.inl ())).comoment ξ) ∧
    ∀ ξ : G.LieAlg, e' (e.symm ((T.action (.inr ())).comoment ξ)) =
      (T'.action (.inr ())).comoment ξ := by
  have hext : ∀ {x y : T'.carrier},
      (∀ g ν, cotangentEval g ν (e'.symm x) = cotangentEval g ν (e'.symm y)) → x = y :=
    fun h ↦ e'.symm.injective (ext_cotangentEval h)
  refine ⟨fun a b ↦ ?_, fun k a ↦ hext fun g ν ↦ ?_, fun k a ↦ hext fun g ν ↦ ?_,
    fun ξ ↦ hext fun g ν ↦ ?_, fun ξ ↦ hext fun g ν ↦ ?_⟩
  · let f : T.carrier →ₐ[ℂ] T'.carrier := e'.toAlgHom.comp e.symm.toAlgHom
    have hf : ∀ x, f (e x) = e' x := fun x ↦ congrArg e' (e.symm_apply_apply x)
    have hgen : Algebra.adjoin ℂ (e '' (Set.range (baseFunction (G := G)) ∪
        Set.range (fibreFunction (G := G)))) = ⊤ := by
      have h1 := AlgHom.map_adjoin e.toAlgHom
        (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G)))
      rw [adjoin_cotangentFunctions, Algebra.map_top] at h1
      exact h1.symm.trans ((AlgHom.range_eq_top _).2 e.surjective)
    refine map_bracket_of_adjoin_eq_top T.poisson T'.poisson f hgen ?_ a b
    rintro _ ⟨_, ⟨x, rfl⟩ | ⟨η, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩ | ⟨ζ, rfl⟩, rfl⟩
    · rw [hf, hf, h.bracket_base, h'.bracket_base, map_zero]
    · rw [T.poisson.bracket_swap, T'.poisson.bracket_swap, hf, hf, h.bracket_fibre_base,
        h'.bracket_fibre_base, neg_neg, neg_neg, hf]
    · rw [hf, hf, h.bracket_fibre_base, h'.bracket_fibre_base, map_neg, hf]
    · rw [hf, hf, h.bracket_fibre, h'.bracket_fibre, map_neg, hf]
  · rw [e'.symm_apply_apply, cotangentEval_act_left h, cotangentEval_act_left h',
      e'.symm_apply_apply]
  · rw [e'.symm_apply_apply, cotangentEval_act_right h, cotangentEval_act_right h',
      e'.symm_apply_apply]
  · rw [e'.symm_apply_apply, cotangentEval_comoment_left h, cotangentEval_comoment_left h']
  · rw [e'.symm_apply_apply, cotangentEval_comoment_right h, cotangentEval_comoment_right h']

/-- The twisted cotangent bundle and its symmetry are unique up to isomorphism. -/
theorem IsCotangentThrough.exists_algEquiv [Algebra.Smooth ℂ G.functions]
    {Y : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
    {τ : Equiv.Perm (Fin 2) →* (Y.carrier ≃ₐ[ℂ] Y.carrier)} (hσ : IsSymmetry X σ)
    (hX : IsCotangentThrough θ X σ) (hτ : IsSymmetry Y τ) (hY : IsCotangentThrough θ Y τ) :
    ∃ f : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, f (X.poisson.bracket a b) = Y.poisson.bracket (f a) (f b)) ∧
      (∀ i (g : G.Point) a, f ((X.action i).act g a) = (Y.action i).act g (f a)) ∧
      (∀ i (ξ : G.LieAlg), f ((X.action i).comoment ξ) = (Y.action i).comoment ξ) ∧
      ∀ p a, f (σ p a) = τ p (f a) := by
  let u : Unit ⊕ Unit ≃ Fin 2 := (finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit).symm
  have hθ := hX.1
  obtain ⟨e, he, hes⟩ := hX.exists_trivialization hσ 1 u
  obtain ⟨e', he', hes'⟩ := hY.exists_trivialization hτ 1 u
  obtain ⟨hbr, hl, hr, hlc, hrc⟩ := isomorphic_of_isCotangentTrivialization he he'
  let f : X.carrier ≃ₐ[ℂ] Y.carrier := e.symm.trans e'
  have ht : ∀ g : G.Point, (g.comp (θ : G.functions →ₐ[ℂ] G.functions)).comp
      (θ : G.functions →ₐ[ℂ] G.functions) = g := fun g ↦ AlgHom.ext fun x ↦ congrArg g (hθ x)
  have hmap : ∀ ξ, PointDerivation.map θ (PointDerivation.map θ ξ) = ξ := fun ξ ↦
    PointDerivation.ext fun x ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (hθ x)
  have hact : ∀ (Z : HamiltonianAlgebra fun _ : Fin 2 ↦ G) (g : G.Point) (z : Z.carrier),
      (Z.action 1).act g z = ((actThrough θ Z 1).action 1).act
        (g.comp (θ : G.functions →ₐ[ℂ] G.functions)) z := fun Z g z ↦ Eq.symm <|
    (DFunLike.congr_fun (act_actThrough_self θ Z 1 _) z).trans (by rw [ht]; rfl)
  have hcom : ∀ (Z : HamiltonianAlgebra fun _ : Fin 2 ↦ G) (ξ : G.LieAlg), (Z.action 1).comoment ξ =
      ((actThrough θ Z 1).action 1).comoment (PointDerivation.map θ ξ) := fun Z ξ ↦ Eq.symm <|
    (comoment_actThrough_self θ Z 1 _).trans (by rw [hmap])
  refine ⟨f, hbr, fun i g a ↦ ?_, fun i ξ ↦ ?_, fun p a ↦ ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by decide +revert
    · exact hl g a
    · exact (congrArg f (hact X g a)).trans ((hr _ a).trans (hact Y g (f a)).symm)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by decide +revert
    · exact hlc ξ
    · exact (congrArg f (hcom X ξ)).trans ((hrc _).trans (hcom Y ξ).symm)
  · obtain rfl | rfl : p = 1 ∨ p = Equiv.swap 0 1 := by decide +revert
    · rw [map_one, map_one]
      rfl
    · refine e'.symm.injective (ext_cotangentEval fun g ν ↦ ?_)
      have h1 := hes g ν (e.symm a)
      have h2 := hes' g ν (e.symm a)
      rw [e.apply_symm_apply] at h1
      exact (congrArg (cotangentEval g ν) (e'.symm_apply_apply _)).trans (h1.trans h2.symm)

end StatementNotions
