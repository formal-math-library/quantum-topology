import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.MapGerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkPairings

/-!
# The stalks of a sheaf of maps

Let a pairing identify a Weil sheaf `H` with the sheaf of the maps from `W` to `D`. Let the members
of `W` be constant over a closed subset near a point, and let `D` vanish outside this subset. Then
the stalks of `H` at the point are the maps between the stalks of `W` and of `D`.

## Main definitions and results

* `WebsterWilliamson.IsMapsPairing π`: the pairing identifies a sheaf with a sheaf of maps.
* `WebsterWilliamson.IsMapsPairing.eq_zero`, `WebsterWilliamson.IsMapsPairing.exists_eq`: the
  stalks.
-/

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

/-- A pairing of the sheaf `H` with `W` identifies it with the sheaf of the maps from `W` to `D`. -/
def IsMapsPairing {H W D : Charts.WeilSheaf S F R} (π : H.obj ⊗ W.obj ⟶ D.obj) : Prop :=
  ∃ e : ∀ X : Chart S F, H.obj.obj (op X) ≃ₗ[R]
      ((Over.forget X).op ⋙ W.obj ⟶ (Over.forget X).op ⋙ D.obj),
    ∀ {X Y : Chart S F} (g : Y ⟶ X) (s : H.obj.obj (op X)) (t : W.obj.obj (op Y)),
      π.app (op Y) (H.obj.map g.op s ⊗ₜ[R] t) = (e X s).app (op (Over.mk g)) t

section

variable {H W D : Charts.WeilSheaf S F R} {π : H.obj ⊗ W.obj ⟶ D.obj} {P Q : GeometricPoint S F}

/-- The pairing of the stalks of level `i`, on germs of sections of a level `n` that is larger. -/
theorem stalkPairing_germ (a : Q ⟶ P) {i n : ℕ} (h : i ≤ n)
    (s : H.obj.obj (op (Q.scheme.toChart n)))
    {Q' : GeometricPoint S F} (b : Q' ⟶ Q) (t : W.obj.obj (op (Q'.scheme.toChart i))) :
    stalkPairing π P.toPoint (op i) ((levelSystem H ⋙ P.toPoint.sheafFiber).map (homOfLE h).op
        (germ (levelSheaf H n) a s)) (germ (levelSheaf W i) (b ≫ a) t) =
      germ (levelSheaf D i) (b ≫ a) (π.app (op (Q'.scheme.toChart i))
        (H.obj.map (chartMap b.1 h).op s ⊗ₜ[R] t)) := by
  have h₀ : H.obj.map (chartMap b.1 (le_refl i)).op (H.obj.map (chartMap (𝟙 Q.scheme) h).op s) =
      H.obj.map (chartMap b.1 h).op s := by
    rw [← Category.comp_id b.1, ← map_chartMap_comp H b.1 (𝟙 _) (le_refl i) h]
    simp
  have h₁ : (levelSystem H ⋙ P.toPoint.sheafFiber).map (homOfLE h).op (germ (levelSheaf H n) a s) =
      germ (levelSheaf H i) (b ≫ a) (H.obj.map (chartMap b.1 h).op s) := by
    have h₂ := germ_app (K := levelSheaf H n) (K' := levelSheaf H i)
      ((levelSystem H).map (homOfLE h).op) a s
    have h₃ := germ_map_chartMap b a (H.obj.map (chartMap (𝟙 Q.scheme) h).op s)
    exact h₂.symm.trans (h₃.symm.trans (congrArg (germ (levelSheaf H i) (b ≫ a)) h₀))
  exact (congrArg (fun y ↦ stalkPairing π P.toPoint (op i) y (germ (levelSheaf W i) (b ≫ a) t))
    h₁).trans (stalkPairing_toPresheafFiber (π := π) _ i _ t)

end

variable [IsNoetherianRing R] {P : GeometricPoint S F} {H W D : Charts.WeilSheaf S F R}
  {π : H.obj ⊗ W.obj ⟶ D.obj} (hπ : IsMapsPairing π) {p : LisseEtale S F}
  {Z U : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hU : IsOpen U)
  (hW : ∀ i, IsConstantOver (Z ∩ U) (levelSheaf W i)) (hD : VanishesOutside Z D)
  {f : P.scheme ⟶ p} (hf : IsEtale f) (hP : Weil.spectrumMap f P.prime ∈ Z ∩ U)

include hπ hZ hU hW hD hf hP

/-- A germ of maps is zero if its values are. -/
theorem IsMapsPairing.eq_zero {n : ℕ} (y : (levelSystem H ⋙ P.toPoint.sheafFiber).obj (op n))
    (hy : ∀ (i : ℕ) (h : i ≤ n) x, stalkPairing π P.toPoint (op i)
      ((levelSystem H ⋙ P.toPoint.sheafFiber).map (homOfLE h).op y) x = 0) : y = 0 := by
  obtain ⟨e, he⟩ := hπ
  obtain ⟨Q, a, s, rfl⟩ := exists_germ_eq (K := levelSheaf H n) y
  obtain ⟨Q', b, h⟩ := exists_app_eq_zero hZ hU hW hD hf hP n a (e _ s) fun i h Q' b t ↦
    (congrArg (germ (levelSheaf D i) (b ≫ a)) (he (chartMap b.1 h) s t)).symm.trans
      ((stalkPairing_germ a h s b t).symm.trans (hy i h _))
  have h₁ : H.obj.map (chartMap b.1 (le_refl n)).op s = 0 := by
    refine (e _).map_eq_zero_iff.1 (NatTrans.ext (funext fun q ↦
      ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)))
    have h₂ := he q.unop.hom (H.obj.map (chartMap b.1 (le_refl n)).op s) t
    have h₃ := he (q.unop.hom ≫ chartMap b.1 (le_refl n)) s t
    have h₄ : H.obj.map (q.unop.hom ≫ chartMap b.1 (le_refl n)).op s =
      H.obj.map q.unop.hom.op (H.obj.map (chartMap b.1 (le_refl n)).op s) :=
      congr($(H.obj.map_comp (chartMap b.1 (le_refl n)).op q.unop.hom.op) s)
    rw [h₄] at h₃
    exact h₂.symm.trans (h₃.trans congr(($h).app q t))
  have h₂ := germ_map_chartMap b a s
  exact h₂.symm.trans ((congrArg (germ (levelSheaf H n) (b ≫ a)) h₁).trans
    (map_zero (germ (levelSheaf H n) (b ≫ a)).hom))

/-- The maps of the stalks come from maps of the sheaves near the point. -/
theorem IsMapsPairing.exists_eq
    [∀ i, Module.FinitePresentation R (P.toPoint.sheafFiber.obj (levelSheaf D i) : ModuleCat.{0} R)]
    (ψ : levelSystem W ⋙ P.toPoint.sheafFiber ⟶ levelSystem D ⋙ P.toPoint.sheafFiber) (n : ℕ) :
    ∃ y : (levelSystem H ⋙ P.toPoint.sheafFiber).obj (op n), ∀ (i : ℕ) (h : i ≤ n) x,
      stalkPairing π P.toPoint (op i)
        ((levelSystem H ⋙ P.toPoint.sheafFiber).map (homOfLE h).op y) x = ψ.app (op i) x := by
  obtain ⟨e, he⟩ := hπ
  obtain ⟨Q, a, φ, hφ⟩ := exists_presheafHom hZ hU hW hD hf hP n ψ
  obtain ⟨s, rfl⟩ := (e _).surjective φ
  refine ⟨germ (levelSheaf H n) a s, fun i h x ↦ ?_⟩
  obtain ⟨Q₁, a₁, t, rfl⟩ := exists_germ_eq (K := levelSheaf W i) x
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨Q', b, b₁, -⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a) (Over.mk a₁)
  let t' : W.obj.obj (op (Q'.left.scheme.toChart i)) := (levelSheaf W i).obj.map b₁.left.1.op t
  have h₁ : germ (levelSheaf W i) a₁ t = germ (levelSheaf W i) (b.left ≫ a) t' :=
    (germ_map (levelSheaf W i) b₁.left a₁ t).symm.trans
      (congrArg (fun g ↦ germ (levelSheaf W i) g t') ((Over.w b₁).trans (Over.w b).symm))
  rw [h₁]
  exact (stalkPairing_germ a h s b.left t').trans ((congrArg (germ (levelSheaf D i) (b.left ≫ a))
    (he (chartMap b.left.1 h) s t')).trans (hφ i h b.left t'))

end WebsterWilliamson
