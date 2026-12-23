import Canon.Lemmas.LanglandsSatake.Fibre.SwapWindows

/-!
# The twisted exchanges from exchanged readings

Two transports, of `(A, B)` over that of `A` and of `(B, A)` over that of `B`, are exchanged by a
morphism `A ⊗ B ⟶ B ⊗ A` when it carries the reading of a class at the generic fibre to the one
with the factors exchanged. On windows such exchanges of a pair and of its objects with the unit,
over the same transports of the factors, exchange the products on cohomology after twists.

## Main definitions

* `LanglandsSatake.PairingWindows.IsExchanged`: transports of two pairs exchanged by a morphism.

## Main results

* `LanglandsSatake.exists_exchanged_readings`: the exchange of the readings from classes of
  modules on products of windows.
* `LanglandsSatake.PairingWindows.exists_twisted_swaps`: the twisted exchanges on cohomology.
-/

noncomputable section

universe t w v v' v'' u u' u'' w' v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Readings

variable {k : Type t} [Field k] {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
  [Preadditive D'] [Linear k D'] (H : D ⥤ ModuleCat.{t} k) (H' : D' ⥤ ModuleCat.{t} k)
  [H'.Additive] [H'.Linear k] (S : D' ⥤ D) (τ : S ⋙ H ⟶ H') {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (F : C ⥤ ModuleCat.{t} k) {A B : C} {Q Q' P P' : Type*}
  [AddCommGroup Q] [Module k Q] [AddCommGroup Q'] [Module k Q']
  [AddCommGroup P] [Module k P] [AddCommGroup P'] [Module k P']
  {T : FactorTransport.{t, w'} k (F.obj A) Q} {T' : FactorTransport.{t, w'} k (F.obj B) Q'}
  {box : Q ⊗[k] (F.obj B : Type t) →ₗ[k] P} {box' : Q' ⊗[k] (F.obj A : Type t) →ₗ[k] P'}
  {j : F.obj (A ⊗ B) →ₗ[k] P} {j' : F.obj (B ⊗ A) →ₗ[k] P'}
  (S₁ : PairTransport T box j) (S₂ : PairTransport T' box' j')

/-- **The exchange of the readings**: if the generic readings are classes of modules up to
endomorphisms, every map of the modules comes from one of the objects and one map exchanges the
factors on classes, then some morphism exchanges the readings. -/
theorem exists_exchanged_readings {X : D} {X' : D'} [Module.Finite k (H'.obj X')]
    (κ : F.obj (A ⊗ B) → H.obj X) (κ' : F.obj (B ⊗ A) → H'.obj X')
    (φ : H.obj X → (F.obj A : Type t) ⊗[k] (F.obj B : Type t))
    (φ' : H'.obj X' → (F.obj B : Type t) ⊗[k] (F.obj A : Type t))
    (u : X ⟶ X) (u' : X' ⟶ X') (hu' : Function.Bijective (H'.map u').hom)
    (hgen : ∀ v, S₁.res₁ (S₁.family v) =
      S₁.box₁ (T.source.rTensor (F.obj B) (φ ((H.map u).hom (κ v)))))
    (hgen' : ∀ v, S₂.res₁ (S₂.family v) =
      S₂.box₁ (T'.source.rTensor (F.obj A) (φ' ((H'.map u').hom (κ' v)))))
    (hexchange : ∀ w : X ⟶ S.obj X', ∃ e : A ⊗ B ⟶ B ⊗ A, ∀ v,
      κ' ((F.map e).hom v) = (τ.app X').hom ((H.map w).hom (κ v)))
    (w₀ : X ⟶ S.obj X')
    (hw₀ : ∀ z, φ' ((τ.app X').hom ((H.map w₀).hom z)) = TensorProduct.comm k _ _ (φ z)) :
    ∃ e : A ⊗ B ⟶ B ⊗ A, ∀ v, ∃ t,
      S₁.res₁ (S₁.family v) = S₁.box₁ (T.source.rTensor (F.obj B) t) ∧
      S₂.res₁ (S₂.family ((F.map e).hom v)) =
        S₂.box₁ (T'.source.rTensor (F.obj A) (TensorProduct.comm k _ _ t)) := by
  obtain ⟨w, hw⟩ := exists_hom_undo H H' S τ u u' hu' w₀
  obtain ⟨e, he⟩ := hexchange w
  refine ⟨e, fun v => ⟨_, hgen v, ?_⟩⟩
  have hw' : (H'.map u').hom ((τ.app X').hom ((H.map w).hom (κ v))) =
      (τ.app X').hom ((H.map w₀).hom ((H.map u).hom (κ v))) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hw) (κ v)
  rw [hgen', he, hw', hw₀]

variable [F.Monoidal] [∀ A, FiniteDimensional k (F.obj A)]

/-- **The twisted exchange from exchanged readings.** -/
theorem exists_twisted_swap_of_exchanged_readings (hj : Function.Injective j)
    (hj' : Function.Injective j')
    {lA : F.obj A →ₗ[k] Q} {θA : F.obj A ≃ₗ[k] F.obj A} {ξA : F.obj A →ₗ[k] T.classes}
    (hξA₁ : T.res₁ ∘ₗ ξA = T.source) (hξA₀ : T.res₀ ∘ₗ ξA = lA ∘ₗ θA.toLinearMap)
    {lB : F.obj B →ₗ[k] Q'} {θB : F.obj B ≃ₗ[k] F.obj B} {ξB : F.obj B →ₗ[k] T'.classes}
    (hξB₁ : T'.res₁ ∘ₗ ξB = T'.source) (hξB₀ : T'.res₀ ∘ₗ ξB = lB ∘ₗ θB.toLinearMap)
    (hμ : ∀ t, j ((Functor.LaxMonoidal.μ F A B).hom t) = box (lA.rTensor (F.obj B) t))
    (hμ' : ∀ t, j' ((Functor.LaxMonoidal.μ F B A).hom t) = box' (lB.rTensor (F.obj A) t))
    (hres : ∀ v, S₁.res₀ (S₁.family v) = j v) (hres' : ∀ v, S₂.res₀ (S₂.family v) = j' v)
    (h : ∃ e : A ⊗ B ⟶ B ⊗ A, ∀ v, ∃ t,
      S₁.res₁ (S₁.family v) = S₁.box₁ (T.source.rTensor (F.obj B) t) ∧
      S₂.res₁ (S₂.family ((F.map e).hom v)) =
        S₂.box₁ (T'.source.rTensor (F.obj A) (TensorProduct.comm k _ _ t))) :
    ∃ s : A ⊗ B ⟶ B ⊗ A, ∀ x y, (F.map s).hom (tensorImage F A B (θA x) y) =
      tensorImage F B A (θB y) x := by
  obtain ⟨R, hR⟩ := S₁.exists_restriction hξA₁ hξA₀
  obtain ⟨R', hR'⟩ := S₂.exists_restriction hξB₁ hξB₀
  have key : ∀ v t, S₁.res₁ (S₁.family v) = S₁.box₁ (T.source.rTensor (F.obj B) t) → R v = t :=
    fun v t h => by
      obtain ⟨v', rfl⟩ := R.surjective t
      rw [← (hR v').1] at h
      rw [S₁.family_injective (S₁.res₁_injective h)]
  have key' : ∀ v t, S₂.res₁ (S₂.family v) = S₂.box₁ (T'.source.rTensor (F.obj A) t) →
      R' v = t :=
    fun v t h => by
      obtain ⟨v', rfl⟩ := R'.surjective t
      rw [← (hR' v').1] at h
      rw [S₂.family_injective (S₂.res₁_injective h)]
  have hid : ∀ {E : C} (v : F.obj E), (F.map (𝟙 E)).hom v = v := fun v => by
    rw [F.map_id]
    rfl
  have hf := map_eq_of_transport F S₁ j hj hμ (𝟙 _) (fun v => v)
    (fun v => (hres v).trans (congrArg j (hid v).symm)) R fun v => (hR v).2
  have hf' := map_eq_of_transport F S₂ j' hj' hμ' (𝟙 _) (fun v => v)
    (fun v => (hres' v).trans (congrArg j' (hid v).symm)) R' fun v => (hR' v).2
  simp only [hid] at hf hf'
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x y => ?_⟩
  obtain ⟨t, h₁, h₂⟩ := he (R.symm (x ⊗ₜ y))
  obtain rfl : x ⊗ₜ[k] y = t := (R.apply_symm_apply _).symm.trans (key _ _ h₁)
  have hx : tensorImage F A B (θA x) y = R.symm (x ⊗ₜ y) := by
    rw [hf (R.symm (x ⊗ₜ y)), R.apply_symm_apply]
    rfl
  rw [hx, hf' ((F.map e).hom (R.symm (x ⊗ₜ y))), key' _ _ h₂]
  rfl

end Readings

namespace PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)

/-- Transports of the pairs `(A, B)` and `(B, A)` over those of their first objects, read at the
special fibres as the pairings, whose generic readings some morphism `A ⊗ B ⟶ B ⊗ A` exchanges. -/
def IsExchanged {A B : C} {b b' c : ℕ} (T : FactorTransport.{t, w} k (F.obj A) (W.cl k A b c))
    (T' : FactorTransport.{t, w} k (F.obj B) (W.cl k B b' c)) : Prop :=
  ∃ (S : PairTransport T (W.bottomBox k bottom A B b c)
        (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (S' : PairTransport T' (W.bottomBox k bottom B A b' c)
        (W.pair k B A 0 b' c ∘ₗ bottom (B ⊗ A) c)),
    (∀ v, S.res₀ (S.family v) = W.pair k A B 0 b c (bottom (A ⊗ B) c v)) ∧
    (∀ v, S'.res₀ (S'.family v) = W.pair k B A 0 b' c (bottom (B ⊗ A) c v)) ∧
    ∃ e : A ⊗ B ⟶ B ⊗ A, ∀ v, ∃ t,
      S.res₁ (S.family v) = S.box₁ (T.source.rTensor (F.obj B) t) ∧
      S'.res₁ (S'.family ((F.map e).hom v)) =
        S'.box₁ (T'.source.rTensor (F.obj A) (TensorProduct.comm k _ _ t))

variable [F.Monoidal] [∀ A, FiniteDimensional k (F.obj A)] (unit : F.obj (𝟙_ C))
  (unit_bijective : Function.Bijective fun r : k => r • unit)
  (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
  (lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
      W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
  (cancel_box : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
  (hμ : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
    W.pair k A B 0 b c (bottom (A ⊗ B) c ((Functor.LaxMonoidal.μ F A B).hom (x ⊗ₜ y))) =
      W.box k A B 0 b c (lift A b c x) (bottom B b y))

/-- A number above thirteen others. -/
private theorem exists_le_bound (n a₁ a₂ a₃ c₁ c₂ c₃ m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : ∃ K, n ≤ K ∧
    (a₁ ≤ K ∧ a₂ ≤ K ∧ a₃ ≤ K) ∧ (c₁ ≤ K ∧ c₂ ≤ K ∧ c₃ ≤ K) ∧
      m₁ ≤ K ∧ m₂ ≤ K ∧ m₃ ≤ K ∧ m₄ ≤ K ∧ m₅ ≤ K ∧ m₆ ≤ K :=
  ⟨n + a₁ + a₂ + a₃ + c₁ + c₂ + c₃ + m₁ + m₂ + m₃ + m₄ + m₅ + m₆, by omega⟩

/-- The level `K` and twice that level, and their difference, are as far apart as needed. -/
private theorem le_level {K m : ℕ} (h : m ≤ K) :
    K + m ≤ K + K ∧ m ≤ K + K - K ∧ K + K - K + m ≤ K + K := by
  omega

omit [∀ P, EnoughInjectives (M P)] in
include unit_bijective lift_spec cancel_box hμ in
/-- **The twisted exchanges on cohomology** from exchanged readings of the pairs, the transports
of the objects being shared between the pairs and their products with the unit. -/
theorem exists_twisted_swaps (A B : C) (hexchanged : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    ∃ (TA : FactorTransport.{t, w} k (F.obj A) (W.cl k A b c))
      (TB : FactorTransport.{t, w} k (F.obj B) (W.cl k B (c - b) c))
      (T₁ : FactorTransport.{t, w} k (F.obj (𝟙_ C)) (W.cl k (𝟙_ C) (c - b) c))
      (T₁' : FactorTransport.{t, w} k (F.obj (𝟙_ C)) (W.cl k (𝟙_ C) b c)),
      W.IsExchanged bottom TA TB ∧ W.IsExchanged bottom TA T₁ ∧ W.IsExchanged bottom TB T₁' ∧
      Nonempty (PairTransport T₁ (W.bottomBox k bottom (𝟙_ C) (𝟙_ C) (c - b) c)
        (W.pair k (𝟙_ C) (𝟙_ C) 0 (c - b) c ∘ₗ bottom (𝟙_ C ⊗ 𝟙_ C) c)) ∧
      Nonempty (PairTransport T₁' (W.bottomBox k bottom (𝟙_ C) (𝟙_ C) b c)
        (W.pair k (𝟙_ C) (𝟙_ C) 0 b c ∘ₗ bottom (𝟙_ C ⊗ 𝟙_ C) c))) :
    ∃ θA θB θ₁ θ₁',
      (∃ s : A ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ A, ∀ x y, (F.map s).hom
        (tensorImage F A (𝟙_ C) ((θA : _ ≃ₗ[k] _) x) y) =
          tensorImage F (𝟙_ C) A ((θ₁ : _ ≃ₗ[k] _) y) x) ∧
      (∃ s : B ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ B, ∀ x y, (F.map s).hom
        (tensorImage F B (𝟙_ C) ((θB : _ ≃ₗ[k] _) x) y) =
          tensorImage F (𝟙_ C) B ((θ₁' : _ ≃ₗ[k] _) y) x) ∧
      ∃ s : A ⊗ B ⟶ B ⊗ A, ∀ x y, (F.map s).hom (tensorImage F A B (θA x) y) =
        tensorImage F B A (θB y) x := by
  obtain ⟨n, hn⟩ := hexchanged
  choose nl hl using lift_spec
  choose nc hc using cancel_box
  choose nμ hμ using hμ
  obtain ⟨K, hK, ⟨lA, lB, l₁⟩, ⟨cA, cB, c₁⟩, mAB, mBA, mA₁, m₁A, mB₁, m₁B⟩ :=
    exists_le_bound n (nl A) (nl B) (nl (𝟙_ C)) (nc A) (nc B) (nc (𝟙_ C)) (nμ A B) (nμ B A)
      (nμ A (𝟙_ C)) (nμ (𝟙_ C) A) (nμ B (𝟙_ C)) (nμ (𝟙_ C) B)
  obtain ⟨TA, TB, T₁, T₁', ⟨S, S', hS, hS', h⟩, ⟨SA, SA', hSA, hSA', hA⟩,
    ⟨SB, SB', hSB, hSB', hB⟩, ⟨S₁⟩, ⟨S₁'⟩⟩ := hn K (K + K) hK (le_level hK).1
  have hbox : ∀ (A B : C) (b c : ℕ), nμ A B ≤ b → b + nμ A B ≤ c → ∀ t,
      (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) ((Functor.LaxMonoidal.μ F A B).hom t) =
        W.bottomBox k bottom A B b c ((lift A b c).rTensor (F.obj B) t) := by
    intro A B b c hb hc
    refine LinearMap.congr_fun (?_ : (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) ∘ₗ
      (Functor.LaxMonoidal.μ F A B).hom = W.bottomBox k bottom A B b c ∘ₗ
        (lift A b c).rTensor (F.obj B))
    exact TensorProduct.ext' fun x y => hμ A B b c hb hc x y
  obtain ⟨-, θA, ξA, hA₁, hA₀⟩ := SA.exists_twist unit unit_bijective
    (F.mapIso (ρ_ A)).toLinearEquiv (lift A K (K + K))
    (hl A K (K + K) lA (le_level lA).1) (hc A K (K + K) cA (le_level cA).1)
  obtain ⟨-, θB, ξB, hB₁, hB₀⟩ := SB.exists_twist unit unit_bijective
    (F.mapIso (ρ_ B)).toLinearEquiv (lift B (K + K - K) (K + K))
    (hl B _ _ (le_level lB).2.1 (le_level lB).2.2) (hc B _ _ (le_level cB).2.1 (le_level cB).2.2)
  obtain ⟨-, θ₁, ξ₁, h₁₁, h₁₀⟩ := S₁.exists_twist unit unit_bijective
    (F.mapIso (ρ_ (𝟙_ C))).toLinearEquiv (lift (𝟙_ C) (K + K - K) (K + K))
    (hl (𝟙_ C) _ _ (le_level l₁).2.1 (le_level l₁).2.2)
    (hc (𝟙_ C) _ _ (le_level c₁).2.1 (le_level c₁).2.2)
  obtain ⟨-, θ₁', ξ₁', h₁₁', h₁₀'⟩ := S₁'.exists_twist unit unit_bijective
    (F.mapIso (ρ_ (𝟙_ C))).toLinearEquiv (lift (𝟙_ C) K (K + K))
    (hl (𝟙_ C) _ _ l₁ (le_level l₁).1) (hc (𝟙_ C) _ _ c₁ (le_level c₁).1)
  exact ⟨θA, θB, θ₁, θ₁',
    exists_twisted_swap_of_exchanged_readings F SA SA' SA.conditions.1 SA'.conditions.1
      hA₁ hA₀ h₁₁ h₁₀ (hbox _ _ _ _ mA₁ (le_level mA₁).1)
      (hbox _ _ _ _ (le_level m₁A).2.1 (le_level m₁A).2.2) hSA hSA' hA,
    exists_twisted_swap_of_exchanged_readings F SB SB' SB.conditions.1 SB'.conditions.1
      hB₁ hB₀ h₁₁' h₁₀' (hbox _ _ _ _ (le_level mB₁).2.1 (le_level mB₁).2.2)
      (hbox _ _ _ _ m₁B (le_level m₁B).1) hSB hSB' hB,
    exists_twisted_swap_of_exchanged_readings F S S' S.conditions.1 S'.conditions.1
      hA₁ hA₀ hB₁ hB₀ (hbox _ _ _ _ mAB (le_level mAB).1)
      (hbox _ _ _ _ (le_level mBA).2.1 (le_level mBA).2.2) hS hS' h⟩

end PairingWindows

end SatakePackage.LanglandsSatake

end
