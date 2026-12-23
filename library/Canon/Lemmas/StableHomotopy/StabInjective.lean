import Canon.Lemmas.StableHomotopy.ThomNorm
import Canon.Lemmas.StableHomotopy.ThomPoint

/-!
# Injectivity of stabilisation maps and of the maps into a colimit of spectra

The stabilisation maps `[p, A, v] ↦ [f p, (e, A), (v, 0)]` of the Thom spaces of frames are
injective when the map `f` of the total spaces is injective and detects the group. For a sequence
of spectra whose maps are injective on the `n`-th spaces, the maps of the `n`-th spaces into the
`n`-th space of the colimit are injective, and a point of the next stage has the class of a point
of a stage exactly when it is its image. The topology of the `n`-th space of the colimit is the
final one.

## Main statements

* `SequentialSpectrum.quot_mk_eq_iff`: two points have the same class in the colimit exactly when
  they meet under the maps of the sequence.
* `SequentialSpectrum.colimitIncl_app_injective`: the maps into the colimit are injective when the
  maps of the sequence are.
* `SequentialSpectrum.isOpen_colimit_iff`: the open sets of a space of the colimit.
* `StiefelThom.Space.stab_injective`: injectivity of the stabilisation maps of Thom spaces.
* `MilnorJoin.Point.exists_of_smul_mapFun_eq`: an element that takes a point of the image of the
  join of a homomorphism into this image lies in the image of the homomorphism.
-/

open Matrix CategoryTheory

namespace SequentialSpectrum

universe u

variable (F : ℕ → SequentialSpectrum.{u}) (f : ∀ m, F m ⟶ F (m + 1))

/-- The step of a sequence of spectra on the disjoint union of the `n`-th spaces: a point of the
`n`-th space of `F m` goes to its image in the `n`-th space of `F (m + 1)`. -/
def colimitStep (n : ℕ) (a : Σ m, (F m).space n) : Σ m, (F m).space n :=
  ⟨a.1 + 1, Hom.app (f a.1) n a.2⟩

theorem colimitStep_iterate_fst (n i : ℕ) (a : Σ m, (F m).space n) :
    ((colimitStep F f n)^[i] a).1 = a.1 + i := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    change a.1 + 1 + i = a.1 + (i + 1)
    omega

theorem colimitStep_injective (n : ℕ) (hf : ∀ m, Function.Injective (Hom.app (f m) n)) :
    Function.Injective (colimitStep F f n) := by
  rintro ⟨m, x⟩ ⟨m', y⟩ h
  obtain rfl : m = m' := Nat.succ_injective (congrArg Sigma.fst h)
  exact congrArg (Sigma.mk m) (hf m (eq_of_heq (Sigma.mk.inj h).2))

theorem quot_mk_colimitStep_iterate (n i : ℕ) (a : Σ m, (F m).space n) :
    (Quot.mk _ ((colimitStep F f n)^[i] a) : ColimitSpace F f n) = Quot.mk _ a := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    exact (Quot.sound (r := fun a b : Σ m, (F m).space n =>
      b = ⟨a.1 + 1, Hom.app (f a.1) n a.2⟩) (a := a) rfl).symm

/-- Two points of the spaces of a sequence of spectra have the same class in the colimit exactly
when they have the same image at some later stage. -/
theorem quot_mk_eq_iff (n : ℕ) (a b : Σ m, (F m).space n) :
    (Quot.mk _ a : ColimitSpace F f n) = Quot.mk _ b ↔
      ∃ i j, (colimitStep F f n)^[i] a = (colimitStep F f n)^[j] b := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact ⟨1, 0, hab.symm⟩
    | refl a => exact ⟨0, 0, rfl⟩
    | symm a b _ ih =>
      obtain ⟨i, j, hij⟩ := ih
      exact ⟨j, i, hij.symm⟩
    | trans a b d _ _ ih₁ ih₂ =>
      obtain ⟨i, j, hij⟩ := ih₁
      obtain ⟨k, l, hkl⟩ := ih₂
      refine ⟨k + i, j + l, ?_⟩
      rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply, Nat.add_comm k j,
        Function.iterate_add_apply, hkl, ← Function.iterate_add_apply]
  · rintro ⟨i, j, h⟩
    rw [← quot_mk_colimitStep_iterate F f n i a, h, quot_mk_colimitStep_iterate]

/-- The maps of the `n`-th spaces of a sequence of spectra into the `n`-th space of the colimit
are injective when the maps of the sequence are injective on the `n`-th spaces. -/
theorem colimitIncl_app_injective (n : ℕ) (hf : ∀ m, Function.Injective (Hom.app (f m) n))
    (m : ℕ) : Function.Injective (Hom.app (colimitIncl F f m) n) := by
  intro x y h
  obtain ⟨i, j, hij⟩ := (quot_mk_eq_iff F f n ⟨m, x⟩ ⟨m, y⟩).1 h
  have h1 := congrArg Sigma.fst hij
  rw [colimitStep_iterate_fst, colimitStep_iterate_fst] at h1
  obtain rfl : i = j := Nat.add_left_cancel h1
  exact eq_of_heq (Sigma.mk.inj ((colimitStep_injective F f n hf).iterate i hij)).2

/-- For a sequence of spectra whose maps are injective on the `n`-th spaces, a point of the stage
`m + 1` has the class in the colimit of a point of the stage `m` exactly when it is its image. -/
theorem colimitIncl_succ_app_eq_iff (n : ℕ) (hf : ∀ m, Function.Injective (Hom.app (f m) n))
    (m : ℕ) (x : (F m).space n) (y : (F (m + 1)).space n) :
    Hom.app (colimitIncl F f (m + 1)) n y = Hom.app (colimitIncl F f m) n x ↔
      y = Hom.app (f m) n x := by
  have h : Hom.app (colimitIncl F f m) n x =
      Hom.app (colimitIncl F f (m + 1)) n (Hom.app (f m) n x) :=
    (congrArg (fun φ : F m ⟶ colimit F f => Hom.app φ n x) (colimitIncl_comp F f m)).symm
  rw [h]
  exact ⟨fun e => colimitIncl_app_injective F f n hf (m + 1) e, fun e => e ▸ rfl⟩

/-- A subset of the `n`-th space of the colimit of a sequence of spectra is open exactly when its
preimages in the `n`-th spaces of the sequence are open. -/
theorem isOpen_colimit_iff (n : ℕ) (s : Set ((colimit F f).space n)) :
    IsOpen s ↔ ∀ m, IsOpen (Hom.app (colimitIncl F f m) n ⁻¹' s) := by
  have h : IsOpen s ↔ IsOpen ((Quot.mk _ : (Σ m, (F m).space n) → ColimitSpace F f n) ⁻¹' s) :=
    Iff.rfl
  rw [h, isOpen_sigma_iff]
  rfl

end SequentialSpectrum

namespace MilnorJoin.Point

variable {G H : Type*} [Group G] [Group H]

/-- An element of `H` that takes a point of the image of the map of infinite joins induced by a
homomorphism `φ : G → H` to a point of this image lies in the image of `φ`. -/
theorem exists_of_smul_mapFun_eq (φ : G →* H) {h : H} {x y : Point G}
    (e : h • mapFun φ x = mapFun φ y) : ∃ g, φ g = h := by
  obtain ⟨i, hi⟩ := exists_weight_ne_zero x
  have h1 := congrArg (fun z : Point H => z.coord i) e
  change (h • mapFun φ x).coord i = (mapFun φ y).coord i at h1
  rw [smul_coord_of_ne (x := mapFun φ x) hi, mapFun_coord, mapFun_coord] at h1
  exact ⟨y.coord i * (x.coord i)⁻¹, by rw [map_mul, map_inv, ← h1, mul_inv_cancel_right]⟩

end MilnorJoin.Point

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ} {P P' : Type} {c : Bool} {q : ℕ}

theorem cons_injective {α : Type*} {f g : Fin q ⊕ Fin n → α} {a b : α}
    (h : cons f a = cons g b) : f = g := by
  funext i
  rcases i with i | j
  · simpa using congrFun h (Sum.inl i)
  · simpa using congrFun h (Sum.inr j.succ)

theorem consFrame_injective :
    Function.Injective (consFrame : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ → _) := by
  intro A B h
  ext i k
  rcases i with i | j
  · simpa using congrFun (congrFun h (Sum.inl i)) k.succ
  · simpa using congrFun (congrFun h (Sum.inr j.succ)) k.succ

/-- The stabilisation map of disc bundles over an injective map is injective. -/
theorem Disc.stab_injective {f : P → P'} (hf : Function.Injective f) :
    Function.Injective (Disc.stab f : Disc P c q n n → Disc P' c q (n + 1) (n + 1)) := by
  intro x y h
  have h1 : f x.1.1 = f y.1.1 := congrArg (fun d : Disc P' c q (n + 1) (n + 1) => d.1.1) h
  have h2 : consFrame x.1.2.1 = consFrame y.1.2.1 :=
    congrArg (fun d : Disc P' c q (n + 1) (n + 1) => d.1.2.1) h
  have h3 : cons x.1.2.2 (0 : ℝ) = cons y.1.2.2 0 :=
    congrArg (fun d : Disc P' c q (n + 1) (n + 1) => d.1.2.2) h
  exact Subtype.ext (Prod.ext (hf h1) (Prod.ext (consFrame_injective h2) (cons_injective h3)))

variable [MulAction Γ P] [MulAction Γ' P']

/-- The stabilisation map `[p, A, v] ↦ [f p, (e, A), (v, 0)]` of Thom spaces over an injective
equivariant map `f : P → P'`, for a homomorphism `φ : Γ → Γ'`, is injective when every element of
`Γ'` that takes a point of the image of `f` into the image of `f` comes from `Γ`. -/
theorem Space.stab_injective {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hinj : Function.Injective f)
    (hφ : ∀ (γ' : Γ') (p p' : P), γ' • f p = f p' → ∃ γ, φ γ = γ') :
    Function.Injective (Space.stab hρ hf : Space ρ P c n q → Space ρ' P' c (n + 1) q) := by
  have hlen : ∀ x : Disc P c q n n,
      (Disc.stab f x).1.2.2 ⬝ᵥ (Disc.stab f x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 := fun x => by
    change cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 = _
    rw [cons_dotProduct, mul_zero, add_zero]
  intro z w h
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl <;>
    rcases Space.exists_mk_or_eq_base w with ⟨y, rfl⟩ | rfl
  · rcases Space.mk_eq_mk_iff.1 (show Space.mk ρ' (Disc.stab f x) = Space.mk ρ' (Disc.stab f y)
      from h) with ⟨hx, hy⟩ | ⟨γ', hγ'⟩
    · exact Space.mk_eq_mk_iff.2 (Or.inl ⟨(hlen x).symm.trans hx, (hlen y).symm.trans hy⟩)
    · have h1 : γ' • f x.1.1 = f y.1.1 :=
        congrArg (fun d : Disc P' c q (n + 1) (n + 1) => d.1.1) hγ'
      obtain ⟨γ, rfl⟩ := hφ γ' _ _ h1
      exact Space.mk_eq_mk_iff.2 (Or.inr ⟨γ, Disc.stab_injective hinj
        ((Disc.stab_smul hρ hf γ x).trans hγ')⟩)
  · have hx : (Disc.stab f x).1.2.2 ⬝ᵥ (Disc.stab f x).1.2.2 = 1 := Space.mk_eq_base_iff.1 h
    exact Space.mk_eq_base (x := x) ((hlen x).symm.trans hx)
  · have hy : (Disc.stab f y).1.2.2 ⬝ᵥ (Disc.stab f y).1.2.2 = 1 :=
      Space.mk_eq_base_iff.1 h.symm
    exact (Space.mk_eq_base (x := y) ((hlen y).symm.trans hy)).symm
  · rfl

/-- The stabilisation map `[p, A, v] ↦ [f p, (e, A), (v, 0)]` of Thom spaces over an injective
equivariant map `f : P → P'`, for a homomorphism `φ : Γ → Γ'`, is injective when every element of
`Γ'` whose matrix has the entry `1` in the first place, so that it fixes the first coordinate
vector, comes from `Γ`. -/
theorem Space.stab_injective_of_apply_zero {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hinj : Function.Injective f)
    (hφ : ∀ γ' : Γ', (ρ' γ' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 → ∃ γ, φ γ = γ') :
    Function.Injective (Space.stab hρ hf : Space ρ P c n q → Space ρ' P' c (n + 1) q) := by
  have hlen : ∀ x : Disc P c q n n,
      (Disc.stab f x).1.2.2 ⬝ᵥ (Disc.stab f x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 := fun x => by
    change cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 = _
    rw [cons_dotProduct, mul_zero, add_zero]
  intro z w h
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl <;>
    rcases Space.exists_mk_or_eq_base w with ⟨y, rfl⟩ | rfl
  · rcases Space.mk_eq_mk_iff.1 (show Space.mk ρ' (Disc.stab f x) = Space.mk ρ' (Disc.stab f y)
      from h) with ⟨hx, hy⟩ | ⟨γ', hγ'⟩
    · exact Space.mk_eq_mk_iff.2 (Or.inl ⟨(hlen x).symm.trans hx, (hlen y).symm.trans hy⟩)
    · have h2 : consFrame x.1.2.1 * (ρ' γ'⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
          consFrame y.1.2.1 := congrArg (fun d : Disc P' c q (n + 1) (n + 1) => d.1.2.1) hγ'
      have h3 : (ρ' γ'⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
        have h4 := congrFun (congrFun h2 (Sum.inr 0)) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_succ] using h4
      obtain ⟨γ, hγ⟩ := hφ γ'⁻¹ h3
      have hγ2 : φ γ⁻¹ = γ' := by rw [map_inv, hγ, inv_inv]
      subst hγ2
      exact Space.mk_eq_mk_iff.2 (Or.inr ⟨γ⁻¹, Disc.stab_injective hinj
        ((Disc.stab_smul hρ hf γ⁻¹ x).trans hγ')⟩)
  · have hx : (Disc.stab f x).1.2.2 ⬝ᵥ (Disc.stab f x).1.2.2 = 1 := Space.mk_eq_base_iff.1 h
    exact Space.mk_eq_base (x := x) ((hlen x).symm.trans hx)
  · have hy : (Disc.stab f y).1.2.2 ⬝ᵥ (Disc.stab f y).1.2.2 = 1 :=
      Space.mk_eq_base_iff.1 h.symm
    exact (Space.mk_eq_base (x := y) ((hlen y).symm.trans hy)).symm
  · rfl

end StiefelThom
