import Canon.Lemmas.StableHomotopy.BasedSetModel

/-!
# Free modules over the integers in the model of based sets

In the smash structure of based sets (`BasedSetModel`) the integers, based at `0`,
are an S-algebra under multiplication. For a based set `X` the smash product `ℤ ∧ X` carries the
action `(a, (b, x)) ↦ (ab, x)` of `ℤ`: it is the free `ℤ`-module on `X`, one copy of `ℤ` for each
point of `X` other than the base point, glued at `0`. This file computes that action and proves
that the free modules on one point, on two points and on `ℤ` itself are told apart by linear
isomorphisms: a linear map between two of them that is bijective does not exist. It begins with
two general facts: a map of modules over an S-algebra is an isomorphism exactly when its map of
`𝕃`-spectra is.
-/

open CategoryTheory CoordinateFree

noncomputable section

namespace CoordinateFree.LSmashStructure.SAlgebra.Mod

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

/-- A map of `R`-modules whose map of `𝕃`-spectra is an isomorphism is an isomorphism of
`R`-modules: the inverse commutes with the actions. -/
theorem isIso_of_isIso_hom {A B : R.Mod} (g : A ⟶ B) [IsIso g.hom.hom] : IsIso g := by
  have hc : (L.smash.obj R.carrier.obj).map (inv g.hom.hom) ≫ A.obj.act =
      B.obj.act ≫ inv g.hom.hom := by
    rw [IsIso.eq_comp_inv, Category.assoc, ← g.hom.comm, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact ⟨ObjectProperty.homMk ⟨inv g.hom.hom, hc⟩,
    ObjectProperty.hom_ext _ (ModuleSpectrum.Hom.ext (IsIso.hom_inv_id g.hom.hom)),
    ObjectProperty.hom_ext _ (ModuleSpectrum.Hom.ext (IsIso.inv_hom_id g.hom.hom))⟩

/-- An isomorphism of `R`-modules is an isomorphism of the underlying `𝕃`-spectra. -/
theorem isIso_hom_of_isIso {A B : R.Mod} (g : A ⟶ B) [IsIso g] : IsIso g.hom.hom :=
  inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ ModuleSpectrum.forget L).map g))

end CoordinateFree.LSmashStructure.SAlgebra.Mod

namespace BasedSetModel

/-- The action `ℤ ∧ (ℤ ∧ X) → ℤ ∧ X` of `ℤ` on the free module `ℤ ∧ X`, `(a, (b, x)) ↦ (ab, x)`:
the associativity isomorphism followed by the product of `ℤ` on the first two factors. -/
def intFreeAct (X : Alg) : smObj intAlg (smObj intAlg X) ⟶ smObj intAlg X :=
  (assocIso intAlg intAlg X).inv ≫ smMap intMul (𝟙 X)

/-- The action of `ℤ` on `ℤ ∧ X` multiplies the first coordinate: `a · (b, x) = (ab, x)`. -/
theorem fn_intFreeAct_some (X : Alg) (a b : Pt intAlg) (x : Pt X) :
    fn (intFreeAct X) (some (a, ⟨some (b, x), Option.some_ne_none _⟩)) =
      some (⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, x) := by
  change pair (ofCar (M := intAlg) (fn intMul (some (a, b)))) (fo (𝟙 X) x) = _
  rw [fn_intMul_some, ofCar_int _ (mul_ne_zero a.2 b.2), fo_id, pair_some]

/-- A bijective map of based sets is injective on points. -/
theorem fn_injective_of_isIso {M N : Alg} (g : M ⟶ N) [IsIso g] : Function.Injective (fn g) :=
  Function.LeftInverse.injective (g := fn (inv g))
    fun x => congrArg (fun f => fn f x) (IsIso.hom_inv_id g)

/-- A bijective map of based sets is surjective on points. -/
theorem fn_surjective_of_isIso {M N : Alg} (g : M ⟶ N) [IsIso g] : Function.Surjective (fn g) :=
  Function.RightInverse.surjective (g := fn (inv g))
    fun x => congrArg (fun f => fn f x) (IsIso.inv_hom_id g)

/-- A `ℤ`-linear map `g : ℤ ∧ X → ℤ` out of a free module is determined by the values on the
generators: `g (ab, x) = a · g (b, x)`. -/
theorem fn_mul_of_comm {X : Alg} (g : smObj intAlg X ⟶ intAlg)
    (hg : smMap (𝟙 intAlg) g ≫ intMul = intFreeAct X ≫ g) (a b : Pt intAlg) (x : Pt X) :
    fn g (some (⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, x)) = a.1 * fn g (some (b, x)) := by
  have h := congrArg (fun f => fn f (some (a, ⟨some (b, x), Option.some_ne_none _⟩))) hg
  simp only [fn_comp, fn_intFreeAct_some] at h
  rw [← h]
  change fn intMul (pair (fo (𝟙 intAlg) a) (ofCar (M := intAlg) (fn g (some (b, x))))) = _
  rw [fo_id]
  by_cases h0 : fn g (some (b, x)) = 0
  · rw [h0, mul_zero, show ofCar (M := intAlg) (0 : ℤ) = none from ofCar_pt intAlg,
      pair_none_right]
    rfl
  · rw [ofCar_int _ h0, pair_some, fn_intMul_some]

/-- **The free module on two points is not `ℤ`.** If `X` has two points `p ≠ q` other than the
base point, no `ℤ`-linear map `ℤ ∧ X → ℤ` is bijective: the images `a`, `b` of `(1, p)` and
`(1, q)` satisfy `b · a = a · b`, so `(b, p)` and `(a, q)` have the same image. -/
theorem not_isIso_of_comm_of_ne {X : Alg} (p q : Pt X) (hpq : p ≠ q)
    (g : smObj intAlg X ⟶ intAlg) (hg : smMap (𝟙 intAlg) g ≫ intMul = intFreeAct X ≫ g) :
    ¬ IsIso g := by
  intro hiso
  have hinj := fn_injective_of_isIso g
  have hne : ∀ x : Pt X, fn g (some (intOne, x)) ≠ 0 := fun x h0 =>
    Option.some_ne_none _ (hinj (h0.trans (fn_base g).symm))
  have key : ∀ (c : Pt intAlg) (x : Pt X), fn g (some (c, x)) = c.1 * fn g (some (intOne, x)) := by
    intro c x
    rw [← fn_mul_of_comm g hg c intOne x]
    congr 3
    exact Subtype.ext (mul_one c.1).symm
  have h1 := key ⟨_, hne q⟩ p
  have h2 := key ⟨_, hne p⟩ q
  have h3 := hinj (h1.trans ((mul_comm _ _).trans h2.symm))
  exact hpq (congrArg Prod.snd (Option.some.inj h3))

/-- **The free module on one point is not a free module on two points.** If `X` has at most one
point other than the base point and `Y` has two, `p ≠ q`, no `ℤ`-linear map `ℤ ∧ X → ℤ ∧ Y` is
bijective: the preimages `(m, x)` and `(n, x)` of the generators `(1, p)` and `(1, q)` satisfy
`n · (m, x) = m · (n, x)`, while `n · (1, p) = (n, p)` and `m · (1, q) = (m, q)` differ. -/
theorem not_isIso_of_comm_of_subsingleton {X Y : Alg} [Subsingleton (Pt X)] (p q : Pt Y)
    (hpq : p ≠ q) (g : smObj intAlg X ⟶ smObj intAlg Y)
    (hg : smMap (𝟙 intAlg) g ≫ intFreeAct Y = intFreeAct X ≫ g) : ¬ IsIso g := by
  intro hiso
  have hsurj := fn_surjective_of_isIso g
  have key : ∀ (a b c : Pt intAlg) (d : Pt Y) (x : Pt X), fn g (some (b, x)) = some (c, d) →
      fn g (some (⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, x)) =
        some (⟨a.1 * c.1, mul_ne_zero a.2 c.2⟩, d) := by
    intro a b c d x h
    have h' := congrArg (fun f => fn f (some (a, ⟨some (b, x), Option.some_ne_none _⟩))) hg
    simp only [fn_comp, fn_intFreeAct_some] at h'
    rw [← h', ← fn_intFreeAct_some Y a c d]
    congr 1
    change pair (fo (𝟙 intAlg) a) (ofCar (M := smObj intAlg Y) (fn g (some (b, x)))) = _
    rw [fo_id, h, ofCar_mk_some, pair_some]
  have pre : ∀ d : Pt Y, ∃ (m : Pt intAlg) (x : Pt X),
      fn g (some (m, x)) = some (intOne, d) := by
    intro d
    obtain ⟨y, hy⟩ := hsurj (some (intOne, d))
    rcases y with _ | ⟨m, x⟩
    · exact absurd ((fn_base g).symm.trans hy) (Option.some_ne_none _).symm
    · exact ⟨m, x, hy⟩
  obtain ⟨m, x, hm⟩ := pre p
  obtain ⟨n, y, hn⟩ := pre q
  obtain rfl : x = y := Subsingleton.elim _ _
  have h1 := key n m intOne p x hm
  have h2 := key m n intOne q x hn
  have e : (⟨n.1 * m.1, mul_ne_zero n.2 m.2⟩ : Pt intAlg) = ⟨m.1 * n.1, mul_ne_zero m.2 n.2⟩ :=
    Subtype.ext (mul_comm _ _)
  rw [e, h2] at h1
  exact hpq (congrArg Prod.snd (Option.some.inj h1)).symm

/-- The points `1` and `2` of `(ℤ, 0)` differ. -/
theorem intOne_ne_intTwo : intOne ≠ intTwo := fun h =>
  absurd (congrArg Subtype.val h) (by norm_num [intOne, intTwo])

/-- The point `(1, x)` of the free S-module `S ∧ 𝕃X` on a spectrum `X` over `ℝ⁰`, for a point `x`
of `X` other than the base point. -/
def freePt (X : Spectrum.{0, 0} univR0) (x : X.obj.space V0) (hx : x ≠ X.obj.base V0) :
    Pt (pointedSmash.freeSModule X) :=
  ⟨some ((⟨some (), Option.some_ne_none _⟩ : Pt sphere), (⟨x, hx⟩ : Pt (indMonad.free.obj X))),
    Option.some_ne_none _⟩

/-- Every point of the free S-module on `X` other than the base point is some `(1, x)`. -/
theorem exists_eq_freePt (X : Spectrum.{0, 0} univR0) (p : Pt (pointedSmash.freeSModule X)) :
    ∃ x hx, p = freePt X x hx := by
  obtain ⟨_ | ⟨⟨_ | ⟨⟩, hu⟩, ⟨x, hx⟩⟩, hp⟩ := p
  · exact absurd rfl hp
  · exact absurd rfl hu
  · exact ⟨x, hx, rfl⟩

/-- The free S-module on the sphere has one point other than the base point. -/
instance subsingleton_pt_freeSModule_sphere :
    Subsingleton (Pt (pointedSmash.freeSModule sphere.A)) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_eq_freePt _ p
  obtain ⟨y, hy, rfl⟩ := exists_eq_freePt _ q
  rcases x with _ | ⟨⟩
  · exact absurd rfl hx
  · rcases y with _ | ⟨⟩
    · exact absurd rfl hy
    · rfl

/-- The free S-module on `ℤ` has two points other than the base point: `(1, 1)` and `(1, 2)`. -/
theorem freePt_int_ne :
    freePt intAlg.A (1 : ℤ) one_ne_zero ≠ freePt intAlg.A (2 : ℤ) two_ne_zero := by
  intro h
  have h1 := congrArg (fun p : Pt (pointedSmash.freeSModule intAlg.A) => p.1) h
  have h2 : (1 : ℤ) = 2 :=
    congrArg (fun p : Pt sphere × Pt (indMonad.free.obj intAlg.A) => p.2.1) (Option.some.inj h1)
  exact absurd h2 (by norm_num)

/-- The augmentation `S ∧ 𝕃S → S` of the free S-module on the sphere: the structure map `𝕃S → S`
of the `𝕃`-spectrum `S` on the second factor, then the unit isomorphism. -/
def freeSphereAug : pointedSmash.freeSModule sphere.A ⟶ sphere :=
  smMap (𝟙 sphere) (indMonad.adj.counit.app sphere) ≫ unitMapApp sphere

/-- The augmentation sends the point of the free S-module on the sphere to the point of `S`. -/
theorem fn_freeSphereAug (x : Pt (pointedSmash.freeSModule sphere.A)) :
    fn freeSphereAug x.1 = some () := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_freePt _ x
  rcases y with _ | ⟨⟩
  · exact absurd rfl hy
  · change toCar ((pair (fo (𝟙 sphere) _) (fo (indMonad.adj.counit.app sphere) _)).map
      Prod.snd) = _
    rw [fo_id]
    show toCar ((pair (some (⟨some (), Option.some_ne_none _⟩ : Pt sphere))
      (ofCar (M := sphere) (some ()))).map Prod.snd) = _
    rw [ofCar_mk_some, pair_some]
    rfl

/-- The map `ℤ ∧ (S ∧ 𝕃S) → ℤ`, `(a, x) ↦ a`: the augmentation on the second factor, the
symmetry, then the unit isomorphism. -/
def intZeta : smObj intAlg (pointedSmash.freeSModule sphere.A) ⟶ intAlg :=
  smMap (𝟙 intAlg) freeSphereAug ≫ (braidIso intAlg sphere).hom ≫ unitMapApp intAlg

/-- `intZeta` forgets the point of the free S-module on the sphere: `(a, x) ↦ a`. -/
theorem fn_intZeta_some (a : Pt intAlg) (x : Pt (pointedSmash.freeSModule sphere.A)) :
    fn intZeta (some (a, x)) = a.1 := by
  change toCar ((Option.map Prod.swap (pair (fo (𝟙 intAlg) a)
    (ofCar (M := sphere) (fn freeSphereAug x.1)))).map Prod.snd) = _
  rw [fo_id, fn_freeSphereAug, ofCar_mk_some, pair_some]
  rfl

/-- `intZeta` is `ℤ`-linear: `(ab, x) ↦ ab = a · b`. -/
theorem intZeta_comm : smMap (𝟙 intAlg) intZeta ≫ intMul =
    intFreeAct (pointedSmash.freeSModule sphere.A) ≫ intZeta :=
  hom_ext' fun y => by
    rcases y with _ | ⟨a, ⟨_ | ⟨b, x⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · rw [fn_comp, fn_comp, fn_intFreeAct_some, fn_intZeta_some]
      change fn intMul (pair (fo (𝟙 intAlg) a) (ofCar (M := intAlg) (fn intZeta (some (b, x))))) = _
      rw [fo_id, fn_intZeta_some, ofCar_val, pair_some, fn_intMul_some]

/-- The inverse of `intZeta`: `a ↦ (a, x₀)` for the point `x₀` of the free S-module on the
sphere. -/
def intZetaInv : intAlg ⟶ smObj intAlg (pointedSmash.freeSModule sphere.A) :=
  toMk intAlg (fun n : ℤ => if h : n = 0 then none else
    some ((⟨n, h⟩ : Pt intAlg), freePt sphere.A (some ()) (Option.some_ne_none _))) (dif_pos rfl)

/-- `intZeta` is bijective. -/
instance isIso_intZeta : IsIso intZeta := by
  refine ⟨intZetaInv, hom_ext' fun y => ?_, hom_ext' fun n => ?_⟩
  · rcases y with _ | ⟨a, x⟩
    · rfl
    · rw [fn_comp, fn_intZeta_some]
      change (if h : a.1 = 0 then none else some ((⟨a.1, h⟩ : Pt intAlg),
        freePt sphere.A (some ()) (Option.some_ne_none _))) = _
      rw [dif_neg a.2, Subsingleton.elim (freePt sphere.A (some ()) (Option.some_ne_none _)) x]
      rfl
  · rw [fn_comp]
    change fn intZeta (if h : n = 0 then none else some ((⟨n, h⟩ : Pt intAlg),
        freePt sphere.A (some ()) (Option.some_ne_none _))) = n
    by_cases h : n = 0
    · rw [dif_pos h, h]
      rfl
    · rw [dif_neg h, fn_intZeta_some]

/-- A `ℤ`-linear map `g : ℤ ∧ X → ℤ ∧ Y` between free modules multiplies the coefficient: if
`g (b, x) = (c, d)` then `g (ab, x) = (ac, d)`. -/
theorem fn_mul_of_comm_free {X Y : Alg} (g : smObj intAlg X ⟶ smObj intAlg Y)
    (hg : smMap (𝟙 intAlg) g ≫ intFreeAct Y = intFreeAct X ≫ g) (a b c : Pt intAlg) (d : Pt Y)
    (x : Pt X) (h : fn g (some (b, x)) = some (c, d)) :
    fn g (some (⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩, x)) =
      some (⟨a.1 * c.1, mul_ne_zero a.2 c.2⟩, d) := by
  have h' := congrArg (fun f => fn f (some (a, ⟨some (b, x), Option.some_ne_none _⟩))) hg
  simp only [fn_comp, fn_intFreeAct_some] at h'
  rw [← h', ← fn_intFreeAct_some Y a c d]
  congr 1
  change pair (fo (𝟙 intAlg) a) (ofCar (M := smObj intAlg Y) (fn g (some (b, x)))) = _
  rw [fo_id, h, ofCar_mk_some, pair_some]

/-- A bijective `ℤ`-linear map `g : ℤ ∧ X → ℤ ∧ Y` between free modules sends different
generators to multiples of different generators: if `g (1, x) = (c, d)` and `g (1, x') = (c', d)`
then `g (c', x) = (c'c, d) = g (c, x')`, so `x = x'`. -/
theorem generator_injective_of_isIso {X Y : Alg} (g : smObj intAlg X ⟶ smObj intAlg Y)
    (hg : smMap (𝟙 intAlg) g ≫ intFreeAct Y = intFreeAct X ≫ g) [IsIso g] {x x' : Pt X}
    {c c' : Pt intAlg} {d : Pt Y} (h : fn g (some (intOne, x)) = some (c, d))
    (h' : fn g (some (intOne, x')) = some (c', d)) : x = x' := by
  have h1 := fn_mul_of_comm_free g hg c' intOne c d x h
  have h2 := fn_mul_of_comm_free g hg c intOne c' d x' h'
  have e : (⟨c'.1 * c.1, mul_ne_zero c'.2 c.2⟩ : Pt intAlg) = ⟨c.1 * c'.1, mul_ne_zero c.2 c'.2⟩ :=
    Subtype.ext (mul_comm _ _)
  rw [e, ← h2] at h1
  exact congrArg Prod.snd (Option.some.inj (fn_injective_of_isIso g h1))

/-- A bijective map `g : ℤ ∧ X → ℤ ∧ Y` sends a generator `(1, x)` to a point other than the
base point. -/
theorem exists_fn_generator_eq_some {X Y : Alg} (g : smObj intAlg X ⟶ smObj intAlg Y) [IsIso g]
    (x : Pt X) : ∃ (c : Pt intAlg) (d : Pt Y), fn g (some (intOne, x)) = some (c, d) := by
  rcases h : fn g (some (intOne, x)) with _ | ⟨c, d⟩
  · exact absurd (fn_injective_of_isIso g (h.trans (fn_base g).symm)) (Option.some_ne_none _)
  · exact ⟨c, d, rfl⟩

/-- **A free module on three points is not a free module on two points.** If `X` has three
different points other than the base point and `Y` has at most two, no `ℤ`-linear map
`ℤ ∧ X → ℤ ∧ Y` is bijective: two of the three generators would go to multiples of one
generator. -/
theorem not_isIso_of_comm_of_three {X Y : Alg} {p₁ p₂ p₃ : Pt X} (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (h₂₃ : p₂ ≠ p₃) {q₁ q₂ : Pt Y} (hY : ∀ q : Pt Y, q = q₁ ∨ q = q₂)
    (g : smObj intAlg X ⟶ smObj intAlg Y)
    (hg : smMap (𝟙 intAlg) g ≫ intFreeAct Y = intFreeAct X ≫ g) : ¬ IsIso g := by
  intro hiso
  obtain ⟨c₁, d₁, e₁⟩ := exists_fn_generator_eq_some g p₁
  obtain ⟨c₂, d₂, e₂⟩ := exists_fn_generator_eq_some g p₂
  obtain ⟨c₃, d₃, e₃⟩ := exists_fn_generator_eq_some g p₃
  rcases hY d₁ with rfl | rfl <;> rcases hY d₂ with rfl | rfl <;> rcases hY d₃ with rfl | rfl
  · exact h₁₂ (generator_injective_of_isIso g hg e₁ e₂)
  · exact h₁₂ (generator_injective_of_isIso g hg e₁ e₂)
  · exact h₁₃ (generator_injective_of_isIso g hg e₁ e₃)
  · exact h₂₃ (generator_injective_of_isIso g hg e₂ e₃)
  · exact h₂₃ (generator_injective_of_isIso g hg e₂ e₃)
  · exact h₁₃ (generator_injective_of_isIso g hg e₁ e₃)
  · exact h₁₂ (generator_injective_of_isIso g hg e₁ e₂)
  · exact h₁₂ (generator_injective_of_isIso g hg e₁ e₂)

/-- The based set `Z ⊔ {*}` of a set `Z`, as an `𝕃`-spectrum. -/
abbrev optAlg (Z : Type) : Alg := mkAlg (Option Z) none

/-- The augmentation `S ∧ 𝕃(Z ⊔ {*}) → Z ⊔ {*}` of the free S-module on the based set of `Z`:
`(1, z) ↦ z`. -/
def freeOptAug (Z : Type) : pointedSmash.freeSModule (optAlg Z).A ⟶ optAlg Z :=
  toMk (Z := Option Z) (pointedSmash.freeSModule (optAlg Z).A)
    (fun x => x.elim none fun p => p.2.1) rfl

/-- The augmentation sends `(1, z)` to `z`. -/
theorem fn_freeOptAug_some (Z : Type) (s : Pt sphere) (m : Pt (indMonad.free.obj (optAlg Z).A)) :
    fn (freeOptAug Z) (some (s, m)) = m.1 :=
  rfl

/-- The inverse `z ↦ (1, z)` of the augmentation. -/
def freeOptAugInv (Z : Type) : optAlg Z ⟶ pointedSmash.freeSModule (optAlg Z).A :=
  toMk (optAlg Z) (fun z : Option Z => if h : z = none then none else
    some ((⟨some (), Option.some_ne_none _⟩ : Pt sphere),
      (⟨z, h⟩ : Pt (indMonad.free.obj (optAlg Z).A)))) (dif_pos rfl)

/-- The free S-module on the based set of `Z` is that based set: the augmentation is
bijective. -/
instance isIso_freeOptAug (Z : Type) : IsIso (freeOptAug Z) := by
  refine ⟨freeOptAugInv Z, hom_ext' fun y => ?_, hom_ext' fun z => ?_⟩
  · rcases y with _ | ⟨⟨_ | ⟨⟩, hs⟩, ⟨_ | z, hz⟩⟩
    · change (if h : (none : Option Z) = none then none else
        some ((⟨some (), Option.some_ne_none _⟩ : Pt sphere),
          (⟨none, h⟩ : Pt (indMonad.free.obj (optAlg Z).A)))) = none
      exact dif_pos rfl
    · exact absurd rfl hs
    · exact absurd rfl hs
    · exact absurd rfl hz
    · change (if h : (some z : Option Z) = none then none else
        some ((⟨some (), Option.some_ne_none _⟩ : Pt sphere),
          (⟨some z, h⟩ : Pt (indMonad.free.obj (optAlg Z).A)))) = some (_, ⟨some z, hz⟩)
      exact dif_neg (Option.some_ne_none z)
  · rcases z with _ | z
    · change fn (freeOptAug Z) (if h : (none : Option Z) = none then none else
        some ((⟨some (), Option.some_ne_none _⟩ : Pt sphere),
          (⟨none, h⟩ : Pt (indMonad.free.obj (optAlg Z).A)))) = none
      exact congrArg (fn (freeOptAug Z)) (dif_pos rfl)
    · change fn (freeOptAug Z) (if h : (some z : Option Z) = none then none else
        some ((⟨some (), Option.some_ne_none _⟩ : Pt sphere),
          (⟨some z, h⟩ : Pt (indMonad.free.obj (optAlg Z).A)))) = some z
      exact congrArg (fn (freeOptAug Z)) (dif_neg (Option.some_ne_none z))

/-- The two points of the free S-module on the based set `{*, false, true}` other than the base
point differ. -/
theorem freePt_bool_ne :
    freePt (optAlg Bool).A (some true) (Option.some_ne_none _) ≠
      freePt (optAlg Bool).A (some false) (Option.some_ne_none _) := by
  intro h
  have h1 := congrArg (fun p : Pt (pointedSmash.freeSModule (optAlg Bool).A) => p.1) h
  have h2 : (some true : Option Bool) = some false :=
    congrArg (fun p : Pt sphere × Pt (indMonad.free.obj (optAlg Bool).A) => p.2.1)
      (Option.some.inj h1)
  exact absurd h2 (by decide)

end BasedSetModel
