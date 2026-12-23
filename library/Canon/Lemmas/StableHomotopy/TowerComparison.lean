import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannTower
import Canon.Lemmas.StableHomotopy.ColimitDesc
import Canon.Lemmas.StableHomotopy.EquivariantColimit
import Canon.Lemmas.StableHomotopy.ThomPoint
import Canon.Lemmas.SymmetryType.ExtendedGroup

/-!
# The Madsen–Tillmann tower inside the equivariant tower

Let `(H_m, ρ_m, i_m)` be a stabilization of a symmetry type in dimension `n ≥ 1`, with extended
groups `Ĥ_m`. A homomorphism `j : H_m → Ĥ_m` over `A ↦ (1, A)` maps the universal bundle of `H_m`
to that of `Ĥ_{m+1}`, through `î_m ∘ j`, and so the spectrum `Σᵐ MTH_m` to the underlying
spectrum of `Σᵐ MTH_m^β`: on the `q`-th spaces the map is `[e, A, v] ↦ [(î_m j e, 1), A, v]`. It
is injective on every space when `j` is injective with image the kernel of the sign. For
homomorphisms `j_m` and `j_{m+1}` with `j_{m+1} ∘ i_m = î_m ∘ j_m` the maps commute with the
stabilisation maps of the two towers, and a family of such homomorphisms induces a map from
`MTH` to the underlying spectrum of `MTH^β`.

The universal bundle of `Ĥ_m` maps to that of `Ĥ_{m+1}` through `î_m`; this gives an equivariant
map to `Σᵐ MTH_m^β` from the equivariant Thom spectrum formed with the universal bundle of
`Ĥ_m`, which is injective on every space.

## Main definitions

* `SymmetryType.Stabilization.towerComparison`: the map `Σᵐ MTH_m → Σᵐ MTH_m^β` of spectra.
* `SymmetryType.Stabilization.stableComparison`: the map `MTH → MTH^β` of spectra.
* `SymmetryType.Stabilization.universalBundleComparison`: the equivariant map to `Σᵐ MTH_m^β`
  from the spectrum formed with the universal bundle of `Ĥ_m`.
-/

open Matrix CategoryTheory StiefelThom

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n m : ℕ} {P P' : Type} {c : Bool} {q : ℕ}
  [MulAction Γ P] [MulAction Γ' P']

/-- The map of Thom spaces over an injective equivariant map `f : P → P'`, for a homomorphism
`φ : Γ → Γ'`, is injective when every element of `Γ'` that takes a point of the image of `f`
into the image of `f` comes from `Γ`. -/
theorem Space.map_injective {ρ : Γ →* orthogonalGroup (Fin m) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ} {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hinj : Function.Injective f)
    (hφ : ∀ (γ' : Γ') (p p' : P), γ' • f p = f p' → ∃ γ, φ γ = γ') :
    Function.Injective (Space.map hρ hf : Space ρ P c n q → Space ρ' P' c n q) := by
  intro z w h
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl <;>
    rcases Space.exists_mk_or_eq_base w with ⟨y, rfl⟩ | rfl
  · rcases Space.mk_eq_mk_iff.1 (show Space.mk ρ' (Disc.map f x) = Space.mk ρ' (Disc.map f y)
      from h) with ⟨hx, hy⟩ | ⟨γ', hγ'⟩
    · exact Space.mk_eq_mk_iff.2 (Or.inl ⟨hx, hy⟩)
    · have h1 : γ' • f x.1.1 = f y.1.1 := congrArg (fun d : Disc P' c q n m => d.1.1) hγ'
      obtain ⟨γ, rfl⟩ := hφ γ' _ _ h1
      refine Space.mk_eq_mk_iff.2 (Or.inr ⟨γ, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩)
      · exact hinj ((hf γ x.1.1).trans h1)
      · have h2 : x.1.2.1 * (ρ' (φ γ)⁻¹ : Matrix (Fin m) (Fin m) ℝ) = y.1.2.1 :=
          congrArg (fun d : Disc P' c q n m => d.1.2.1) hγ'
        rw [← map_inv, hρ] at h2
        exact h2
      · exact congrArg (fun d : Disc P' c q n m => d.1.2.2) hγ'
  · have hx : (Disc.map f x).1.2.2 ⬝ᵥ (Disc.map f x).1.2.2 = 1 := Space.mk_eq_base_iff.1 h
    exact Space.mk_eq_base (x := x) hx
  · have hy : (Disc.map f y).1.2.2 ⬝ᵥ (Disc.map f y).1.2.2 = 1 := Space.mk_eq_base_iff.1 h.symm
    exact (Space.mk_eq_base (x := y) hy).symm
  · rfl

end StiefelThom

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The map `EH_m → EĤ_{m+1} × {±1}`, `e ↦ (î_m j e, 1)`, of a homomorphism `j : H_m → Ĥ_m`,
for `m = n + k`. -/
def comparisonFun (k : ℕ) (j : T.group k →* T.extendedGroup k) (e : MilnorJoin (T.group k)) :
    ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom :=
  (MilnorJoin.mapFun ((T.extendedIncl k).comp j) e, 1)

theorem comparisonFun_smul (k : ℕ) (j : T.group k →* T.extendedGroup k)
    (hj : ∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) (γ : T.group k)
    (e : MilnorJoin (T.group k)) :
    T.comparisonFun k j (γ • e) = j γ • T.comparisonFun k j e := by
  refine Prod.ext (MilnorJoin.mapFun_smul _ γ e) ?_
  change (1 : ℤˣ) = (T.extendedHom k (j γ)).1 * 1
  rw [hj, mul_one]

theorem continuous_comparisonFun (k : ℕ) (j : T.group k →* T.extendedGroup k)
    (hjc : Continuous j) : Continuous (T.comparisonFun k j) :=
  (MilnorJoin.continuous_mapFun (show Continuous ((T.extendedIncl k).comp j) from
    (T.continuous_extendedIncl k).comp hjc)).prodMk continuous_const

theorem comparisonFun_injective (k : ℕ) (j : T.group k →* T.extendedGroup k)
    (hinj : Function.Injective j) : Function.Injective (T.comparisonFun k j) := fun _ _ h =>
  MilnorJoin.mapFun_injective (show Function.Injective ((T.extendedIncl k).comp j) from
    (T.extendedIncl_injective k).comp hinj) (congrArg Prod.fst h)

variable [NeZero n]

/-- The map `Σᵐ MTH_m → Σᵐ MTH_m^β` of spectra, to the underlying spectrum of the equivariant
one, of a continuous homomorphism `j : H_m → Ĥ_m` over `A ↦ (1, A)`, for `m = n + k`: on the
`q`-th spaces it is `[e, A, v] ↦ [(î_m j e, 1), A, v]`. -/
noncomputable def towerComparison (k : ℕ) (j : T.group k →* T.extendedGroup k)
    (hj : ∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) (hjc : Continuous j) :
    T.madsenTillmannSuspension k ⟶
      (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum :=
  spectrumMap (ρ := T.ρ k) (ρ' := rotation (T.extendedRep k)) (φ := j)
    (fun γ => congrArg Prod.snd (hj γ)) (T.comparisonFun_smul k j hj)
    (T.continuous_comparisonFun k j hjc) true

theorem towerComparison_app_mk (k q : ℕ) (j : T.group k →* T.extendedGroup k)
    (hj : ∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) (hjc : Continuous j)
    (x : Disc (MilnorJoin (T.group k)) true q (n + k) (n + k)) :
    (T.towerComparison k j hj hjc).app q (Space.mk (T.ρ k) x) =
      Space.mk (rotation (T.extendedRep k)) (Disc.map (T.comparisonFun k j) x) :=
  rfl

/-- The map `Σᵐ MTH_m → Σᵐ MTH_m^β` is injective on every space when `j` is injective and its
image is the kernel of the sign `Ĥ_m → {±1}`. -/
theorem towerComparison_app_injective (k q : ℕ) (j : T.group k →* T.extendedGroup k)
    (hj : ∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) (hjc : Continuous j)
    (hinj : Function.Injective j) (hker : ∀ g, (T.extendedHom k g).1 = 1 → ∃ h, j h = g) :
    Function.Injective ((T.towerComparison k j hj hjc).app q) :=
  Space.map_injective (fun γ => congrArg Prod.snd (hj γ)) (T.comparisonFun_smul k j hj)
    (T.comparisonFun_injective k j hinj) fun γ' p p' h => by
      refine hker γ' ?_
      have h2 : (T.extendedHom k γ').1 * 1 = (1 : ℤˣ) := congrArg Prod.snd h
      rwa [mul_one] at h2

/-- For homomorphisms `j : H_m → Ĥ_m` and `j' : H_{m+1} → Ĥ_{m+1}` with `j' ∘ i_m = î_m ∘ j`,
the maps `Σᵐ MTH_m → Σᵐ MTH_m^β` and `Σᵐ⁺¹ MTH_{m+1} → Σᵐ⁺¹ MTH_{m+1}^β` commute with the
stabilisation maps of the two towers. -/
theorem suspensionMap_comp_towerComparison (k : ℕ) (j : T.group k →* T.extendedGroup k)
    (hj : ∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) (hjc : Continuous j)
    (j' : T.group (k + 1) →* T.extendedGroup (k + 1))
    (hj' : ∀ h, T.extendedHom (k + 1) (j' h) = (1, T.ρ (k + 1) h)) (hjc' : Continuous j')
    (hcomp : ∀ h, j' (T.incl k h) = T.extendedIncl k (j h)) :
    T.suspensionMap k ≫ T.towerComparison (k + 1) j' hj' hjc' =
      T.towerComparison k j hj hjc ≫ (T.equivariantSuspensionMap k).hom := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk (rotation (T.extendedRep (k + 1))))
        (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      change MilnorJoin.mapFun ((T.extendedIncl (k + 1)).comp j')
          (MilnorJoin.mapFun (T.incl k) x.1.1) =
        MilnorJoin.mapFun (T.extendedIncl (k + 1))
          (MilnorJoin.mapFun ((T.extendedIncl k).comp j) x.1.1)
      rw [← MilnorJoin.mapFun_comp, ← MilnorJoin.mapFun_comp]
      exact congrArg (fun φ => MilnorJoin.mapFun φ x.1.1)
        (MonoidHom.ext fun h => congrArg (T.extendedIncl (k + 1)) (hcomp h))
    · rfl

theorem equivariantSuspensionMap_hom_comp (k : ℕ) :
    (T.equivariantSuspensionMap k).hom ≫ (T.toEquivariantMadsenTillmann (k + 1)).hom =
      (T.toEquivariantMadsenTillmann k).hom :=
  congrArg GSpectrum.Hom.hom (GSpectrum.colimitIncl_comp T.equivariantMadsenTillmannSuspension
    T.equivariantSuspensionMap k)

/-- The map `MTH → MTH^β` of spectra, to the underlying spectrum of the equivariant one, of a
family of continuous homomorphisms `j_m : H_m → Ĥ_m` over `A ↦ (1, A)` with
`j_{m+1} ∘ i_m = î_m ∘ j_m`: the map of colimits induced by the maps
`Σᵐ MTH_m → Σᵐ MTH_m^β`. -/
noncomputable def stableComparison (j : ∀ k, T.group k →* T.extendedGroup k)
    (hj : ∀ k h, T.extendedHom k (j k h) = (1, T.ρ k h)) (hjc : ∀ k, Continuous (j k))
    (hcomp : ∀ k h, j (k + 1) (T.incl k h) = T.extendedIncl k (j k h)) :
    T.madsenTillmann ⟶ T.equivariantMadsenTillmann.toSequentialSpectrum :=
  SequentialSpectrum.colimitDesc T.madsenTillmannSuspension T.suspensionMap
    (fun k => T.towerComparison k (j k) (hj k) (hjc k) ≫ (T.toEquivariantMadsenTillmann k).hom)
    fun k => by
      rw [← Category.assoc, T.suspensionMap_comp_towerComparison k (j k) (hj k) (hjc k)
        (j (k + 1)) (hj (k + 1)) (hjc (k + 1)) (hcomp k), Category.assoc,
        T.equivariantSuspensionMap_hom_comp k]

theorem stabilization_comp_stableComparison (j : ∀ k, T.group k →* T.extendedGroup k)
    (hj : ∀ k h, T.extendedHom k (j k h) = (1, T.ρ k h)) (hjc : ∀ k, Continuous (j k))
    (hcomp : ∀ k h, j (k + 1) (T.incl k h) = T.extendedIncl k (j k h)) (k : ℕ) :
    T.stabilization k ≫ T.stableComparison j hj hjc hcomp =
      T.towerComparison k (j k) (hj k) (hjc k) ≫ (T.toEquivariantMadsenTillmann k).hom :=
  rfl

/-- The equivariant map to `Σᵐ MTH_m^β`, which is formed with the universal bundle of
`Ĥ_{m+1}`, from the equivariant Thom spectrum `GSpectrum.madsenTillmannSuspension` of `ρ̂_m`,
which is formed with the universal bundle of `Ĥ_m`: the map induced by `î_m : Ĥ_m → Ĥ_{m+1}` on
the universal bundles, `[(e, s), A, v] ↦ [(î_m e, s), A, v]`. -/
noncomputable def universalBundleComparison (k : ℕ) :
    GSpectrum.madsenTillmannSuspension (T.extendedRep k) ⟶
      T.equivariantMadsenTillmannSuspension k where
  hom := spectrumMap (ρ := rotation (T.extendedRep k)) (ρ' := rotation (T.extendedRep k))
    (φ := MonoidHom.id (T.extendedGroup k)) (fun _ => rfl)
    (f := ReflectionJoin.map (sign (T.extendedRep k))
      (MonoidHom.id (T.extendedGroup k)) (sign (T.extendedRep k))
      (T.extendedEmbedding k).toMonoidHom (T.extendedIncl k))
    (ReflectionJoin.map_smul (ι := MonoidHom.id (T.extendedGroup k)) (fun _ => rfl)
      (fun _ => rfl))
    (ReflectionJoin.continuous_map (T.continuous_extendedIncl k)) true
  hom_act q g x := by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

/-- The equivariant map from the spectrum formed with the universal bundle of `Ĥ_m` to
`Σᵐ MTH_m^β` is injective on every space. -/
theorem universalBundleComparison_app_injective (k q : ℕ) :
    Function.Injective ((T.universalBundleComparison k).hom.app q) :=
  Space.map_injective (φ := MonoidHom.id (T.extendedGroup k)) (fun _ => rfl)
    (ReflectionJoin.map_smul (ι := MonoidHom.id (T.extendedGroup k)) (fun _ => rfl)
      (fun _ => rfl))
    (fun _ _ h => Prod.ext (MilnorJoin.mapFun_injective (T.extendedIncl_injective k)
      (congrArg (fun p : MilnorJoin (T.extendedGroup (k + 1)) × ℤˣ => p.1) h))
      (congrArg (fun p : MilnorJoin (T.extendedGroup (k + 1)) × ℤˣ => p.2) h))
    fun γ' _ _ _ => ⟨γ', rfl⟩

/-! ### The tower of orthogonal groups -/

/-- For the tower of orthogonal groups, the homomorphism `j_m : O(m) → Ĥ_m`,
`A ↦ (diag(A, I₃), (1, A))`, for `m = n + k`. -/
def fullSection (n k : ℕ) : (full n).group k →* (full n).extendedGroup k :=
  MonoidHom.codRestrict
    (MonoidHom.prod
      (show (full n).group k →* (full n).group (k + 3) from
        (signBlock (n + k)).comp (MonoidHom.inr ℤˣ (orthogonalGroup (Fin (n + k)) ℝ)))
      (MonoidHom.inr ℤˣ (orthogonalGroup (Fin (n + k)) ℝ)))
    ((full n).extendedGroup k) fun _ => ((full n).mem_extendedGroup_iff k).2 rfl

theorem extendedHom_fullSection (n k : ℕ) (A : (full n).group k) :
    (full n).extendedHom k (fullSection n k A) = (1, (full n).ρ k A) :=
  rfl

theorem continuous_fullSection (n k : ℕ) : Continuous (fullSection n k) :=
  Continuous.subtype_mk (((continuous_signBlock (n + k)).comp
    (continuous_const.prodMk continuous_id)).prodMk (continuous_const.prodMk continuous_id)) _

theorem fullSection_injective (n k : ℕ) : Function.Injective (fullSection n k) := fun _ _ h =>
  congrArg (fun g : (full n).extendedGroup k => g.1.2.2) h

theorem exists_fullSection_eq (n k : ℕ) (g : (full n).extendedGroup k)
    (hg : ((full n).extendedHom k g).1 = 1) : ∃ A, fullSection n k A = g := by
  refine ⟨g.1.2.2, Subtype.ext (Prod.ext ?_ (Prod.ext hg.symm rfl))⟩
  have h : g.1.1 = signBlock (n + k) g.1.2 := g.2
  have h2 : g.1.2 = (1, g.1.2.2) := Prod.ext hg rfl
  exact (congrArg (signBlock (n + k)) h2).symm.trans h.symm

/-- The homomorphisms `j_m` of the tower of orthogonal groups are compatible with the
inclusions: `j_{m+1} ∘ i_m = î_m ∘ j_m`. -/
theorem fullSection_incl (n k : ℕ) (A : (full n).group k) :
    fullSection n (k + 1) ((full n).incl k A) = (full n).extendedIncl k (fullSection n k A) :=
  Subtype.ext (Prod.ext (succEmbedding_signBlock (n + k) 1 A).symm rfl)

end SymmetryType.Stabilization
