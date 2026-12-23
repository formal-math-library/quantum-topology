import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Colimits of values of homological functors

Let `Ψ 0, Ψ 1, ..` be homological functors with maps `Ψ d F ⟶ Ψ (d + 1) (W F)`.  On bounded objects
`Ψ d` sees, for large `d`, only the reflection to a class `𝒪 d`, on which it is corepresented by
`y d`.  If maps from `F d a` to objects of `𝒪 d` give maps from `y d`, one for each element of
`U a`, then the colimit of the groups `Ψ d (F d a)` is `U a`.

## Main results

* `SatakeTheory.MainEquivalence.exists_addEquiv_of_transfers`
-/

universe w

open CategoryTheory Filter Function Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {𝒥 𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]

/-- Homological functors do not see the reflections whose fibres they do not see. -/
theorem bijective_map_of_isZero (H : 𝒞 ⥤ AddCommGrpCat.{w}) [H.IsHomological] {A F T : 𝒞}
    {i : A ⟶ F} {r : F ⟶ T} {δ : T ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk i r δ ∈ distTriang 𝒞)
    (h₀ : IsZero (H.obj A)) (h₁ : IsZero (H.obj (A⟦(1 : ℤ)⟧))) : Bijective (H.map r) := by
  have h₂ := (H.map_distinguished_exact _ h).mono_g (h₀.eq_of_src _ _)
  have h₃ := (H.map_distinguished_exact _ (rot_of_distTriang _ h)).epi_f (h₁.eq_of_tgt _ _)
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1 h₂, (AddCommGrpCat.epi_iff_surjective _).1 h₃⟩

variable {s : TStructure 𝒞}

/-- **Reflections are bounded**: if the reflection of a bounded object to a class is bounded from
below after truncation, then it is bounded like the object. -/
theorem le_of_reflection {𝒪 : ObjectProperty 𝒞} [𝒪.IsStableUnderShift ℤ] {A F T : 𝒞} {a : A ⟶ F}
    {r : F ⟶ T} {δ : T ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk a r δ ∈ distTriang 𝒞) {b : ℤ} (hF : s.le b F)
    (hA : 𝒪.leftOrthogonal A) (hT : 𝒪 ((s.truncGT b).obj T)) : s.le b T ∧ s.le (b + 1) A := by
  have : s.IsLE F b := ⟨hF⟩
  obtain ⟨g, hg⟩ : ∃ g : A⟦(1 : ℤ)⟧ ⟶ _, (s.truncGTπ b).app T = δ ≫ g :=
    Triangle.yoneda_exact₃ _ h _ (s.zero (r ≫ (s.truncGTπ b).app T) b (b + 1))
  have h₀ : (s.truncGTπ b).app T = 0 := by
    rw [hg, 𝒪.leftOrthogonal.le_shift 1 _ hA g hT, comp_zero]
  have hT' : s.IsLE T b := (s.isLE_iff_orthogonal b (b + 1) rfl T).2 fun Y f _ => by
    rw [← s.π_descTruncGT f b (b + 1) rfl, h₀, zero_comp]
  have : s.IsLE (T⟦(-1 : ℤ)⟧) (b + 1) := s.isLE_shift T b (-1) (b + 1)
  have : s.IsLE F (b + 1) := s.isLE_of_le F b (b + 1)
  exact ⟨hT'.le, (s.isLE₂ _ (inv_rot_of_distTriang _ h) (b + 1) ‹_› ‹_›).le⟩

variable {𝒪 : ℕ → ObjectProperty 𝒞} [∀ d, (𝒪 d).IsStableUnderShift ℤ]
  {Ψ : ℕ → 𝒞 ⥤ AddCommGrpCat.{w}} [∀ d, (Ψ d).IsHomological] {W W' : 𝒞 ⥤ 𝒞} (adj : W ⊣ W')
  (h𝒪 : ∀ᶠ d in atTop, ∀ F, ∃ (A T : 𝒞) (a : A ⟶ F) (r : F ⟶ T) (δ : T ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk a r δ ∈ distTriang 𝒞 ∧ 𝒪 d T ∧ (𝒪 d).leftOrthogonal A)
  (h𝒪' : ∀ d b T, 𝒪 d T → 𝒪 d ((s.truncGT b).obj T))
  (hW : ∀ᶠ d in atTop, ∀ S, 𝒪 (d + 1) S → 𝒪 d (W'.obj S))
  (hΨ : ∀ b, ∀ᶠ d in atTop, ∀ A, s.le b A → (𝒪 d).leftOrthogonal A → IsZero ((Ψ d).obj A))
  {y : ℕ → 𝒞} {m : ∀ d, W.obj (y d) ⟶ y (d + 1)} {κ : ∀ d, Ψ d ⟶ W ⋙ Ψ (d + 1)}
  {j : ∀ d, (Ψ d).obj (y d)}
  (hj : ∀ d, (Ψ (d + 1)).map (m d) ((κ d).app _ (j d)) = j (d + 1))
  (hΨ' : ∀ b, ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 d T →
    Bijective fun f : y d ⟶ T => (Ψ d).map f (j d))
  {F : ℕ → 𝒥 → 𝒞} {g : ∀ d a, W.obj (F d a) ⟶ F (d + 1) a} {L U : 𝒥 → Type*}
  [∀ a, AddCommGroup (L a)] [∀ a, AddCommGroup (U a)] {γ : ∀ d a, (Ψ d).obj (F d a) →+ L a}
  (hγ : ∀ a (x : L a), ∃ᶠ d in atTop, ∃ v, γ d a v = x)
  (hγ' : ∀ a, ∀ᶠ n in atTop,
    (∀ d ≥ n, Injective ((κ d).app (F d a) ≫ (Ψ (d + 1)).map (g d a))) → Injective (γ n a))
  (Φ : ∀ d a, U a → ∀ {S : 𝒞}, (F d a ⟶ S) → (y d ⟶ S))

include h𝒪 h𝒪' hW hΨ hj hΨ' hγ hγ' in
/-- **The colimit of the values of the functors `Ψ d`**. -/
theorem exists_addEquiv_of_transfers
    (h : ∀ a, ∃ b : ℤ, ∀ᶠ d in atTop, s.le b (F d a) ∧
      (∀ {S S' : 𝒞} (r : F d a ⟶ S) (f : S ⟶ S') x, 𝒪 d S → 𝒪 d S' →
        Φ d a x (r ≫ f) = Φ d a x r ≫ f) ∧
      (∀ {S : 𝒞} (r : F d a ⟶ S) x x', 𝒪 d S → Φ d a (x + x') r = Φ d a x r + Φ d a x' r) ∧
      (∀ {A T : 𝒞} (i : A ⟶ F d a) (r : F d a ⟶ T) (δ : T ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk i r δ ∈ distTriang 𝒞 → 𝒪 d T → (𝒪 d).leftOrthogonal A →
          Bijective fun x => Φ d a x r) ∧
      (∀ {S : 𝒞} (r : F (d + 1) a ⟶ S) x, 𝒪 (d + 1) S → m d ≫ Φ (d + 1) a x r =
        (adj.homEquiv _ _).symm (Φ d a x (adj.homEquiv _ _ (g d a ≫ r)))) ∧
      ∀ v, γ (d + 1) a ((Ψ (d + 1)).map (g d a) ((κ d).app _ v)) = γ d a v) :
    ∃ θ : ∀ a, U a ≃+ L a, ∀ {a a' : 𝒥} (f : U a → U a') (f' : L a → L a'),
      (∃ᶠ d in atTop, ∃ n : F d a ⟶ F d a', (∀ {S : 𝒞} (r : F d a' ⟶ S) x, 𝒪 d S →
        Φ d a' (f x) r = Φ d a x (n ≫ r)) ∧ ∀ v, γ d a' ((Ψ d).map n v) = f' (γ d a v)) →
          ∀ x, θ a' (f x) = f' (θ a x) := by
  -- elements that agree
  let R (d : ℕ) (a : 𝒥) (v : (Ψ d).obj (F d a)) (x : U a) : Prop :=
    ∀ (S : 𝒞) (r : F d a ⟶ S), 𝒪 d S → (Ψ d).map r v = (Ψ d).map (Φ d a x r) (j d)
  have key (a : 𝒥) : ∀ᶠ d in atTop, (∀ v, ∃ x, R d a v x) ∧ (∀ x, ∃! v, R d a v x) ∧
      (∀ v x x', R d a v x → R d a v x' → x = x') ∧
      (∀ v v' x x', R d a v x → R d a v' x' → R d a (v + v') (x + x')) ∧
      (∀ v x, R d a v x → R (d + 1) a ((Ψ (d + 1)).map (g d a) ((κ d).app _ v)) x) ∧
      ∀ v, γ (d + 1) a ((Ψ (d + 1)).map (g d a) ((κ d).app _ v)) = γ d a v := by
    obtain ⟨b, h⟩ := h a
    filter_upwards [h, h𝒪, hW, hΨ (b + 1), hΨ' b] with d ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ h𝒪 hW hΨ hΨ'
    obtain ⟨A, T, i, r, δ, hr, hT, hA⟩ := h𝒪 (F d a)
    obtain ⟨hTb, hAb⟩ := le_of_reflection hr h₁ hA (h𝒪' d b T hT)
    have hA' : (𝒪 d).leftOrthogonal (A⟦(1 : ℤ)⟧) := (𝒪 d).leftOrthogonal.le_shift 1 _ hA
    have hAb' : s.le (b + 1) (A⟦(1 : ℤ)⟧) :=
      s.le_monotone (by omega) _ (s.le_shift (b + 1) 1 b (by omega) _ hAb)
    have hi := bijective_map_of_isZero (Ψ d) hr (hΨ A hAb hA) (hΨ _ hAb' hA')
    have hx := h₄ i r δ hr hT hA
    have hR (v x) : R d a v x ↔ (Ψ d).map r v = (Ψ d).map (Φ d a x r) (j d) := by
      refine ⟨fun h => h T r hT, fun h S r' hS => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f : T ⟶ S, r' = r ≫ f := Triangle.yoneda_exact₂ _ hr r' (hA _ hS)
      rw [Functor.map_comp_apply, h, h₂ r f x hT hS, Functor.map_comp_apply]
    refine ⟨fun v => ?_, fun x => ?_, fun v x x' h h' => ?_, fun v v' x x' h h' => ?_,
      fun v x h S r' hS => ?_, h₆⟩
    · obtain ⟨f, hf⟩ := (hΨ' T hTb hT).2 ((Ψ d).map r v)
      obtain ⟨x, rfl⟩ := hx.2 f
      exact ⟨x, (hR v x).2 hf.symm⟩
    · simp only [hR]
      exact hi.existsUnique _
    · exact hx.1 ((hΨ' T hTb hT).1 (((hR v x).1 h).symm.trans ((hR v x').1 h')))
    · rw [hR, map_add, (hR v x).1 h, (hR v' x').1 h', h₃ r x x' hT, Functor.map_add]
      rfl
    · have hc {F' : 𝒞} (f : F' ⟶ W'.obj S) (v : (Ψ d).obj F') :
          (Ψ (d + 1)).map ((adj.homEquiv _ _).symm f) ((κ d).app _ v) =
            (Ψ (d + 1)).map (adj.counit.app S) ((κ d).app _ ((Ψ d).map f v)) := by
        rw [adj.homEquiv_counit, Functor.map_comp_apply]
        exact congrArg _ (ConcreteCategory.congr_hom ((κ d).naturality f) v).symm
      have h₇ := hc (adj.homEquiv _ _ (g d a ≫ r')) v
      rw [Equiv.symm_apply_apply, h _ _ (hW S hS), ← hc, ← h₅ r' x hS] at h₇
      rw [← Functor.map_comp_apply, h₇, Functor.map_comp_apply, hj]
  choose n h using fun a => eventually_atTop.1 ((key a).and (hγ' a))
  choose v hv hv' using fun a d (hd : d ≥ n a) => (h a d hd).1.2.1
  have h₁ (a d) (hd : d ≥ n a) (c) : (Ψ (d + 1)).map (g d a) ((κ d).app _ (v a d hd c)) =
      v a (d + 1) (by omega) c :=
    hv' _ _ _ _ _ ((h a d hd).1.2.2.2.2.1 _ _ (hv a d hd c))
  have h₂ (a d) (hd : d ≥ n a) (v' : (Ψ d).obj (F d a)) : ∃ c, v' = v a d hd c :=
    ((h a d hd).1.1 v').imp fun c hc => hv' _ _ _ _ _ hc
  have h₃ (a d) (hd : d ≥ n a) {c c'} (hc : v a d hd c = v a d hd c') : c = c' :=
    (h a d hd).1.2.2.1 _ _ _ (hv a d hd c) (hc ▸ hv a d hd c')
  have h₄ (a) (d) (hd : d ≥ n a) : Injective (γ d a) := (h a d hd).2 fun d' hd' x x' hx => by
    obtain ⟨c, rfl⟩ := h₂ a d' (hd.trans hd') x
    obtain ⟨c', rfl⟩ := h₂ a d' (hd.trans hd') x'
    refine congrArg _ (h₃ a (d' + 1) (by omega) ?_)
    rw [← h₁, ← h₁]
    exact hx
  have h₅ (a) (d) (hd : d ≥ n a) (c) : γ d a (v a d hd c) = γ (n a) a (v a (n a) le_rfl c) := by
    induction d, hd using Nat.le_induction with
    | base => rfl
    | succ d hd ih => rw [← ih, ← h₁ a d hd, (h a d hd).1.2.2.2.2.2]
  let θ (a : 𝒥) : U a →+ L a :=
    AddMonoidHom.mk' (fun c => γ (n a) a (v a (n a) le_rfl c)) fun c c' => by
      rw [← map_add]
      exact congrArg _ (hv' _ _ _ _ _
        ((h a (n a) le_rfl).1.2.2.2.1 _ _ _ _ (hv _ _ _ _) (hv _ _ _ _))).symm
  have hθ (a : 𝒥) : Bijective (θ a) := by
    refine ⟨fun c c' hc => h₃ a (n a) le_rfl (h₄ a (n a) le_rfl hc), fun x => ?_⟩
    obtain ⟨d, hd, v', rfl⟩ := frequently_atTop.1 (hγ a x) (n a)
    obtain ⟨c, rfl⟩ := h₂ a d hd v'
    exact ⟨c, (h₅ a d hd c).symm⟩
  refine ⟨fun a => AddEquiv.ofBijective (θ a) (hθ a), fun {a a'} f f' hf c => ?_⟩
  obtain ⟨d, hd, m, hm, hm'⟩ := frequently_atTop.1 hf (max (n a) (n a'))
  have ha := (le_max_left _ _).trans hd
  have ha' := (le_max_right _ _).trans hd
  have h₆ : (Ψ d).map m (v a d ha c) = v a' d ha' (f c) := by
    refine hv' _ _ _ _ _ fun S r hS => ?_
    rw [← Functor.map_comp_apply, hv a d ha c _ _ hS, hm r c hS]
  change γ (n a') a' (v a' (n a') le_rfl (f c)) = f' (γ (n a) a (v a (n a) le_rfl c))
  rw [← h₅ a' d ha', ← h₅ a d ha, ← h₆, hm']

end SatakeTheory.MainEquivalence
