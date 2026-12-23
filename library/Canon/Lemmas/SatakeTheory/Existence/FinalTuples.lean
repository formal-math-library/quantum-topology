import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples
import Canon.Lemmas.SatakeTheory.Existence.FinalSources

/-!
# Final arrows to tuples

In categories over the operators of the factorisation operad in which the objects over a tuple of
colours are tuples of objects, an arrow to such a tuple is final when its members are.  So final
arrows exist over all tuples when they exist over single colours.

## Main results

* `SatakeTheory.isFinalFrom_of_members`
* `SatakeTheory.exists_isFinalFrom_of_members`
* `SatakeTheory.keepsAt_positionMap_of_final`: functors to the sources of final arrows.
-/

universe w

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {𝒴 ℳ : Type*} [Category* 𝒴] [Category* ℳ] {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  {M : ℳ ⥤ FactorisationOperad.{w}} {F : 𝒴 ⥤ ℳ} (hQ : HasTuples Q) (hM : HasTuples M)
  (hF : F ⋙ M = Q) (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)

include hQ hM hF hk

/-- **An arrow to a tuple is final when its members are.** -/
theorem isFinalFrom_of_members {X : FactorisationOperad.{w}} {a : 𝒴} {y : ℳ} {c : F.obj a ⟶ y}
    (hc : M.IsHomLift (𝟙 X) c) {A : Fin X.index.card → 𝒴} {Y : Fin X.index.card → ℳ}
    (π : ∀ b, a ⟶ A b) (ρ : ∀ b, y ⟶ Y b)
    (hπ : ∀ b, Q.IsStronglyCocartesian (positionMap X b) (π b))
    (hρ : ∀ b, M.IsStronglyCocartesian (positionMap X b) (ρ b)) {m : ∀ b, F.obj (A b) ⟶ Y b}
    (hm : ∀ b, IsFinalFrom Q M F (single (X.colour b)) (m b))
    (h : ∀ b, F.map (π b) ≫ m b = c ≫ ρ b) : IsFinalFrom Q M F X c := by
  have hL : HasLifts Q := fun R S f x hx => hQ.hasImages f x hx
  refine ⟨hc, fun b d hd => ?_⟩
  have ha : Q.obj a = X := by
    subst hF
    exact IsHomLift.domain_eq M (𝟙 X) c
  have hy : M.obj y = X := IsHomLift.codomain_eq M (𝟙 X) c
  have hb : Q.obj b = X := by
    subst hF
    exact IsHomLift.domain_eq M (𝟙 X) d
  have hdρ : ∀ i, M.IsHomLift (positionMap X i) (d ≫ ρ i) := fun i => by
    simpa using (inferInstance : M.IsHomLift (𝟙 X ≫ positionMap X i) (d ≫ ρ i))
  have key := fun i => (hm i).existsUnique_over (f := positionMap X i) hF hk hL (d ≫ ρ i)
  choose ψ hψ hu using key
  obtain ⟨θ, ⟨hθ, hθπ⟩, hθu⟩ := hQ.hasMembers (𝟙 X) hb ha π hπ ψ fun i => by
    simpa using (hψ i).1
  refine ⟨θ, ⟨hθ, ?_⟩, fun θ' ⟨hθ', hθc⟩ => hθu θ' ⟨hθ', fun i => hu i _ ⟨?_, ?_⟩⟩⟩
  · have hθF : M.IsHomLift (𝟙 X) (F.map θ ≫ c) := by
      subst hF
      have := isHomLift_map_of_comp F M (𝟙 X) θ
      simpa using (inferInstance : M.IsHomLift (𝟙 X ≫ 𝟙 X) (F.map θ ≫ c))
    refine (hM.hasMembers (𝟙 X) (by subst hF; exact hb) hy ρ hρ (fun i => d ≫ ρ i) fun i => by
      simpa using hdρ i).unique ⟨hθF, fun i => ?_⟩ ⟨hd, fun _ => rfl⟩
    rw [Category.assoc, ← h, ← F.map_comp_assoc, hθπ, (hψ i).2]
  · simpa using (inferInstance : Q.IsHomLift (𝟙 X ≫ positionMap X i) (θ' ≫ π i))
  · rw [F.map_comp, Category.assoc, h, ← Category.assoc, hθc]

/-- Final arrows to the members of a tuple are those of a final arrow to it. -/
theorem exists_isFinalFrom_tuple {X : FactorisationOperad.{w}} {y : ℳ}
    {Y : Fin X.index.card → ℳ} {ρ : ∀ b, y ⟶ Y b}
    (hρ : ∀ b, M.IsStronglyCocartesian (positionMap X b) (ρ b)) (hy : M.obj y = X)
    {A : Fin X.index.card → 𝒴} {m : ∀ b, F.obj (A b) ⟶ Y b}
    (hm : ∀ b, IsFinalFrom Q M F (single (X.colour b)) (m b)) :
    ∃ (a : 𝒴) (π : ∀ b, a ⟶ A b) (c : F.obj a ⟶ y),
      (∀ b, Q.IsStronglyCocartesian (positionMap X b) (π b)) ∧
        (∀ b, F.map (π b) ≫ m b = c ≫ ρ b) ∧ IsFinalFrom Q M F X c := by
  have hA : ∀ b, Q.obj (A b) = single (X.colour b) := fun b => by
    subst hF
    exact @IsHomLift.domain_eq _ _ _ _ M _ _ _ _ (𝟙 _) (m b) (hm b).isHomLift
  obtain ⟨a, π, ha, hπ⟩ := hQ.exists_tuple X A hA
  have hFπ : ∀ b, M.IsHomLift (positionMap X b) (F.map (π b) ≫ m b) := fun b => by
    have := (hm b).isHomLift
    have := hk _ _ _ (hπ b)
    simpa using (inferInstance : M.IsHomLift (positionMap X b ≫ 𝟙 _) (F.map (π b) ≫ m b))
  obtain ⟨c, ⟨hc, hcρ⟩, -⟩ := hM.hasMembers (𝟙 X) (D := F.obj a) (by subst hF; exact ha) hy ρ hρ
    (fun b => F.map (π b) ≫ m b) fun b => by simpa using hFπ b
  exact ⟨a, π, c, hπ, fun b => (hcρ b).symm,
    isFinalFrom_of_members hQ hM hF hk hc π ρ hπ hρ hm fun b => (hcρ b).symm⟩

/-- **Final arrows exist over tuples** when they exist over single colours. -/
theorem exists_isFinalFrom_of_members {X : FactorisationOperad.{w}} {y : ℳ} (hy : M.obj y = X)
    (h : ∀ b ⦃z : ℳ⦄ (ρ : y ⟶ z), M.IsStronglyCocartesian (positionMap X b) ρ →
      ∃ (a : 𝒴) (c : F.obj a ⟶ z), IsFinalFrom Q M F (single (X.colour b)) c) :
    ∃ (a : 𝒴) (c : F.obj a ⟶ y), IsFinalFrom Q M F X c := by
  choose Y ρ hρ using fun b => hM.hasImages (positionMap X b) y hy
  choose A m hm using fun b => h b (ρ b) (hρ b)
  obtain ⟨a, -, c, -, -, hc⟩ := exists_isFinalFrom_tuple hQ hM hF hk hρ hy hm
  exact ⟨a, c, hc⟩

/-- **Functors to the sources of final arrows keep the members** of a tuple. -/
theorem keepsAt_positionMap_of_final {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    {S : 𝒳 ⥤ 𝒴} {T : 𝒳 ⥤ ℳ} (hS : S ⋙ Q = P) (hT : T ⋙ M = P) (σ : S ⋙ F ⟶ T)
    (hσ : ∀ x, IsFinalFrom Q M F (P.obj x) (σ.app x)) (hP : HasLifts P)
    {X : FactorisationOperad.{w}} {x : 𝒳} (hTk : ∀ b, KeepsAt P M T (positionMap X b) x)
    (h : ∀ b ⦃z : ℳ⦄ (ρ : T.obj x ⟶ z), M.IsStronglyCocartesian (positionMap X b) ρ →
      ∃ (a : 𝒴) (c : F.obj a ⟶ z), IsFinalFrom Q M F (single (X.colour b)) c)
    (b : Fin X.index.card) : KeepsAt P Q S (positionMap X b) x := by
  intro y φ hφ
  have hx : P.obj x = X := IsHomLift.domain_eq P (positionMap X b) φ
  choose Y ρ hρ using fun b => hP (positionMap X b) hx
  choose A m hm using fun b => h b (T.map (ρ b)) (hTk b (ρ b) (hρ b))
  obtain ⟨a, π, c, hπ, hcρ, hc⟩ := exists_isFinalFrom_tuple hQ hM hF hk
    (fun b => hTk b (ρ b) (hρ b)) (by subst hT; exact hx) hm
  have := hρ b
  have := hπ b
  exact KeepsAt.of_final hF hk (fun R S f x hx => hQ.hasImages f x hx) hS σ hσ (ρ b) hc (hm b)
    (π b) (hcρ b) φ hφ

end SatakeTheory
