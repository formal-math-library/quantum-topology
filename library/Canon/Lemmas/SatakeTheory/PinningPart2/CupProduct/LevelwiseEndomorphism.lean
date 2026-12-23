import Canon.Lemmas.LanglandsSatake.StableSystem.DescendIso

/-!
# Endomorphisms of a functor given at levels

Let a functor to modules be read, on each object, at every level from some level on, bijectively
and compatibly with transitions. Endomorphisms of the levels that commute with the transitions
and with the maps of objects from some level on give exactly one endomorphism of the functor.

## Main results

* `SatakeTheory.exists_natTrans_of_levels`, `SatakeTheory.natTrans_ext_of_levels`
* `SatakeTheory.levelPrecomp_transition`
-/

universe t w v v' u u'

open CategoryTheory CategoryTheory.StableSystemCat LanglandsSatake

noncomputable section

namespace SatakeTheory

section Levels

variable {k : Type t} [CommRing k] {D : Type u'} [Category.{v'} D] {K : D ⥤ ModuleCat.{t} k}
  {V : D → ℕ → ModuleCat.{t} k} {start : D → ℕ} {good : D → ℕ → Prop}
  (L : ∀ A n, start A ≤ n → (V A n →ₗ[k] K.obj A))
  (hbij : ∀ A n (h : start A ≤ n), Function.Bijective (L A n h))

include hbij in
/-- Endomorphisms of the functor agree when they agree at one level of each object. -/
theorem natTrans_ext_of_levels {η η' : K ⟶ K}
    (h : ∀ A, ∃ (n : ℕ) (hn : start A ≤ n),
      (η.app A).hom ∘ₗ L A n hn = (η'.app A).hom ∘ₗ L A n hn) : η = η' := by
  refine NatTrans.ext (funext fun A => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  obtain ⟨n, hn, he⟩ := h A
  obtain ⟨y, rfl⟩ := (hbij A n hn).2 z
  exact LinearMap.congr_fun he y

include hbij in
/-- **Compatible endomorphisms of the levels give an endomorphism of the functor.** -/
theorem exists_natTrans_of_levels (hgood : ∀ A n, good A n → start A ≤ n)
    (hsucc : ∀ A n, good A n → good A (n + 1)) (hex : ∀ A, ∃ N, ∀ n, N ≤ n → good A n)
    (t : ∀ A n, start A ≤ n → (V A n →ₗ[k] V A (n + 1)))
    (hL : ∀ A n (h : start A ≤ n) (h' : start A ≤ n + 1) y, L A n h y = L A (n + 1) h' (t A n h y))
    (c : ∀ A n, good A n → (V A n →ₗ[k] V A n))
    (hc : ∀ A n (g : good A n) (g' : good A (n + 1)) y,
      t A n (hgood A n g) (c A n g y) = c A (n + 1) g' (t A n (hgood A n g) y))
    (hnat : ∀ {A B} (i : A ⟶ B), ∃ m, ∀ n, m ≤ n → ∃ f : V A n →ₗ[k] V B n,
      (∀ hA hB y, (K.map i).hom (L A n hA y) = L B n hB (f y)) ∧
        ∀ gA gB y, f (c A n gA y) = c B n gB (f y)) :
    ∃ η : K ⟶ K, ∀ A n (g : good A n) y,
      (η.app A).hom (L A n (hgood A n g) y) = L A n (hgood A n g) (c A n g y) := by
  have hup : ∀ A n, good A n → ∀ j, good A (n + j) := fun A n g j => by
    induction j with
    | zero => exact g
    | succ j ih => exact hsucc A _ ih
  have key : ∀ A (F : K.obj A →ₗ[k] K.obj A) n (g : good A n) j (g' : good A (n + j)),
      (∀ y, F (L A n (hgood A n g) y) = L A n (hgood A n g) (c A n g y)) ↔
        ∀ y, F (L A (n + j) (hgood A _ g') y) =
          L A (n + j) (hgood A _ g') (c A (n + j) g' y) := by
    intro A F n g j
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih =>
      intro g'
      have gm := hup A n g j
      have hs : start A ≤ n + j := hgood A _ gm
      have hs' : start A ≤ n + j + 1 := hgood A _ g'
      refine (ih gm).trans ⟨fun hF y => ?_, fun hF y => ?_⟩
      · obtain ⟨x, hx⟩ := (hbij A _ hs).2 (L A _ hs' y)
        obtain rfl : t A _ hs x = y := (hbij A _ hs').1 ((hL A _ hs hs' x).symm.trans hx)
        change F (L A (n + j + 1) hs' _) = L A (n + j + 1) hs' (c A (n + j + 1) g' _)
        rw [← hL A _ hs hs' x, hF x, hL A _ hs hs', hc A _ gm g' x]
      · have hF' : ∀ y, F (L A (n + j + 1) hs' y) =
            L A (n + j + 1) hs' (c A (n + j + 1) g' y) := hF
        rw [hL A _ hs hs', hF', hL A _ hs hs', hc A _ gm g' y]
  have hF : ∀ A, ∃ F : K.obj A →ₗ[k] K.obj A, ∀ n (g : good A n) y,
      F (L A n (hgood A n g) y) = L A n (hgood A n g) (c A n g y) := fun A => by
    obtain ⟨N, hN⟩ := hex A
    have gN := hN N le_rfl
    let e := LinearEquiv.ofBijective (L A N (hgood A N gN)) (hbij A N (hgood A N gN))
    let F : K.obj A →ₗ[k] K.obj A := e.toLinearMap ∘ₗ c A N gN ∘ₗ e.symm.toLinearMap
    have h0 : ∀ y, F (L A N (hgood A N gN) y) = L A N (hgood A N gN) (c A N gN y) := fun y =>
      congrArg (fun z => e (c A N gN z)) (e.symm_apply_apply y)
    refine ⟨F, fun n g => (key A F n g N (hup A n g N)).2 ?_⟩
    have h1 := (key A F N gN n (hup A N gN n)).1 h0
    have tr : ∀ m m' (_ : m = m'),
        (∀ (g : good A m) y, F (L A m (hgood A m g) y) = L A m (hgood A m g) (c A m g y)) →
        ∀ (g : good A m') y, F (L A m' (hgood A m' g) y) = L A m' (hgood A m' g) (c A m' g y) := by
      rintro m _ rfl h
      exact h
    exact tr _ _ (Nat.add_comm N n) (fun _ => h1) _
  choose F hF using hF
  refine ⟨{ app := fun A => ModuleCat.ofHom (F A), naturality := fun A B i => ?_ }, hF⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨m, hm⟩ := hnat i
  obtain ⟨NA, hNA⟩ := hex A
  obtain ⟨NB, hNB⟩ := hex B
  obtain ⟨n, hn⟩ : ∃ n, m + NA + NB ≤ n := ⟨_, le_rfl⟩
  have gA := hNA n (by omega)
  have gB := hNB n (by omega)
  obtain ⟨f, hf, hfc⟩ := hm n (by omega)
  obtain ⟨y, rfl⟩ := (hbij A n (hgood A n gA)).2 z
  change F B ((K.map i).hom (L A n (hgood A n gA) y)) =
    (K.map i).hom (F A (L A n (hgood A n gA) y))
  rw [hf _ (hgood B n gB), hF B n gB, hF A n gA, hf _ (hgood B n gB), hfc gA gB]

end Levels

section Transition

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {k : Type t} [CommRing k]
  (H : ∀ n, C n ⥤ ModuleCat.{t} k) (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

/-- The germ of an element of a level is that of its transition. -/
theorem spreadGerm_transition (A : StableSystem F) {n : ℕ} (hn : A.start ≤ n)
    (y : (H n).obj (A.obj n)) :
    spreadGerm H τ A hn y =
      spreadGerm H τ A (hn.trans (Nat.le_succ n)) ((transition H τ A n hn).hom y) := by
  refine germ_eq_iff.2 ⟨n + 1, fun m hm => ?_⟩
  change spread H τ A n y m = spread H τ A (n + 1) _ m
  induction m, hm using Nat.le_induction with
  | base => rw [spread_self, spread_succ H τ A y le_rfl hn, spread_self]
  | succ m hm ih =>
    rw [spread_succ H τ A y (by omega) (hn.trans (by omega)),
      spread_succ H τ A _ hm (hn.trans (by omega)), ih]

/-- The class from a level is that of its transition. -/
theorem levelPrecomp_transition {D : Type u'} [Category.{v'} D] (G : D ⥤ StableSystemCat R F)
    (A : D) {n : ℕ} (hn : StableSystem.start (G.obj A) ≤ n)
    (hn' : StableSystem.start (G.obj A) ≤ n + 1) (y : (H n).obj (StableSystem.obj (G.obj A) n)) :
    levelPrecomp H τ G A hn y =
      levelPrecomp H τ G A hn' ((transition H τ (G.obj A) n hn).hom y) :=
  spreadGerm_transition H τ (G.obj A) hn y

end Transition

/-- Equalities of values pass to the same maps into an equal module. -/
theorem apply_eq_apply_of_heq {k : Type t} [CommRing k] {D : Type u'} [Category.{v'} D]
    {K K' : D ⥤ ModuleCat.{t} k} (hK : K = K') {A : D}
    {M N : ModuleCat.{t} k} {l : M →ₗ[k] K.obj A} {l' : M →ₗ[k] K'.obj A} (hl : HEq l l')
    {m : N →ₗ[k] K.obj A} {m' : N →ₗ[k] K'.obj A} (hm : HEq m m') {x : M} {y : N}
    (h : l' x = m' y) : l x = m y := by
  subst hK
  rw [eq_of_heq hl, eq_of_heq hm]
  exact h

end SatakeTheory

end
