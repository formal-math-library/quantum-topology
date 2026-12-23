/-
Invariant families of subspaces for a family of inner product spaces acted on by maps that are
closed under composition and adjoints.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Artinian.Module

/-!
# Invariant families of subspaces

A family of inner product spaces `V x`, indexed by objects `x`, with linear maps
`act x y f : V x → V y` for `f : H x y`, closed under composition and under adjoints: this is what a
representation by Hilbert spaces of a category with involution gives. A family of subspaces is
invariant if every `act x y f` carries it into itself.

## Main results

* `StarFamily.Invariant.orthogonal`: the orthogonal family of an invariant family is invariant.
* `StarFamily.Invariant.exists_irreducible_le`: a nonzero invariant family in finite-dimensional
  spaces contains an irreducible one.
* `StarFamily.exists_orthogonal_decomposition`: finite-dimensional spaces are orthogonal sums of
  irreducible invariant families, finitely many of them nonzero at each object.
-/

open scoped InnerProductSpace
open Submodule

namespace StarFamily

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {H : ι → ι → Type*} {V : ι → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]

/-- A family of subspaces is invariant if each of the given maps carries it into itself. -/
def Invariant (act : ∀ x y, H x y → V x →ₗ[𝕜] V y) (W : ∀ x, Submodule 𝕜 (V x)) : Prop :=
  ∀ ⦃x y⦄ (f : H x y), ∀ v ∈ W x, act _ _ f v ∈ W y

/-- An invariant family is irreducible if it is nonzero and the only invariant families inside
it are zero and itself. -/
def Irreducible (act : ∀ x y, H x y → V x →ₗ[𝕜] V y) (W : ∀ x, Submodule 𝕜 (V x)) : Prop :=
  W ≠ ⊥ ∧ Invariant act W ∧ ∀ U, Invariant act U → U ≤ W → U = ⊥ ∨ U = W

/-- The images of a subspace of `V x` under all the given maps that start at `x`. -/
def orbit (act : ∀ x y, H x y → V x →ₗ[𝕜] V y) (x : ι) (U : Submodule 𝕜 (V x)) (y : ι) :
    Submodule 𝕜 (V y) :=
  ⨆ f : H x y, U.map (act _ _ f)

variable {act : ∀ x y, H x y → V x →ₗ[𝕜] V y}

/-- The image of a vector of `U` under one of the maps lies in the orbit of `U`. -/
theorem act_mem_orbit {x y : ι} {U : Submodule 𝕜 (V x)} (f : H x y) {v : V x} (hv : v ∈ U) :
    act _ _ f v ∈ orbit act x U y :=
  mem_iSup_of_mem f (mem_map_of_mem hv)

/-- A sum of invariant families is invariant. -/
theorem Invariant.iSup {J : Type*} {W : J → ∀ x, Submodule 𝕜 (V x)}
    (hW : ∀ j, Invariant act (W j)) : Invariant act fun x => ⨆ j, W j x := by
  intro x y f v hv
  have h : (⨆ j, W j x) ≤ (⨆ j, W j y).comap (act _ _ f) :=
    iSup_le fun j u hu => mem_iSup_of_mem j (hW j f u hu)
  exact h hv

/-- The orbit of a subspace lies in each invariant family that contains the subspace. -/
theorem orbit_le {W : ∀ x, Submodule 𝕜 (V x)} (hW : Invariant act W) {x : ι}
    {U : Submodule 𝕜 (V x)} (hU : U ≤ W x) : orbit act x U ≤ W :=
  fun _ => iSup_le fun f => map_le_iff_le_comap.2 fun v hv => hW f v (hU hv)

/-- An orbit is invariant when the maps are closed under composition. -/
theorem invariant_orbit (comp : ∀ {x y z}, H y z → H x y → H x z)
    (hcomp : ∀ {x y z} (g : H y z) (f : H x y) v, act _ _ (comp g f) v = act _ _ g (act _ _ f v))
    (x : ι) (U : Submodule 𝕜 (V x)) : Invariant act (orbit act x U) := by
  intro y z g v hv
  have h : orbit act x U y ≤ (orbit act x U z).comap (act _ _ g) :=
    iSup_le fun f => map_le_iff_le_comap.2 fun u hu =>
      (hcomp g f u ▸ act_mem_orbit (act := act) (comp g f) hu : act _ _ g (act _ _ f u) ∈ _)
  exact h hv

/-- A subspace lies in its orbit when there is an identity at its object. -/
theorem le_orbit {x : ι} (e : H x x) (he : ∀ v, act _ _ e v = v) (U : Submodule 𝕜 (V x)) :
    U ≤ orbit act x U x :=
  fun v hv => he v ▸ act_mem_orbit (act := act) e hv

/-- The orthogonal family of an invariant family is invariant when the maps are closed under
adjoints. -/
theorem Invariant.orthogonal (adj : ∀ {x y}, H x y → H y x)
    (hadj : ∀ {x y} (f : H x y) v w, ⟪act _ _ f v, w⟫_𝕜 = ⟪v, act _ _ (adj f) w⟫_𝕜)
    {W : ∀ x, Submodule 𝕜 (V x)} (hW : Invariant act W) : Invariant act fun x => (W x)ᗮ := by
  intro x y f v hv
  rw [mem_orthogonal'] at hv ⊢
  intro w hw
  rw [hadj]
  exact hv _ (hW _ w hw)

variable [∀ x, FiniteDimensional 𝕜 (V x)]

/-- In finite-dimensional spaces a nonzero invariant family contains an irreducible one: take a
minimal nonzero subspace of one level that is stable under the maps at that level, and its
orbit. -/
theorem Invariant.exists_irreducible_le
    (comp : ∀ {x y z}, H y z → H x y → H x z)
    (hcomp : ∀ {x y z} (g : H y z) (f : H x y) v, act _ _ (comp g f) v = act _ _ g (act _ _ f v))
    (one : ∀ x, H x x) (hone : ∀ x v, act _ _ (one x) v = v)
    (adj : ∀ {x y}, H x y → H y x)
    (hadj : ∀ {x y} (f : H x y) v w, ⟪act _ _ f v, w⟫_𝕜 = ⟪v, act _ _ (adj f) w⟫_𝕜)
    {W : ∀ x, Submodule 𝕜 (V x)} (hW : Invariant act W) (hne : W ≠ ⊥) :
    ∃ U, U ≤ W ∧ Irreducible act U := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  let S : Set (Submodule 𝕜 (V x)) := {U | U ≤ W x ∧ U ≠ ⊥ ∧ orbit act x U x ≤ U}
  have hS : S.Nonempty :=
    ⟨W x, le_rfl, hx, orbit_le hW le_rfl x⟩
  obtain ⟨U, ⟨hUW, hU, hUU⟩, hmin⟩ := wellFounded_lt.has_min S hS
  refine ⟨orbit act x U, orbit_le hW hUW, ?_, invariant_orbit @comp @hcomp x U, ?_⟩
  · intro h
    have := le_orbit (act := act) (one x) (hone x) U
    rw [congrFun h x] at this
    exact hU (le_bot_iff.1 this)
  · intro T hT hTU
    by_cases hTx : T x = ⊥
    · left
      refine funext fun y => (Submodule.eq_bot_iff _).2 fun t ht => ?_
      have h : ∀ w ∈ orbit act x U y, ⟪w, t⟫_𝕜 = 0 := by
        intro w hw
        have hle : orbit act x U y ≤ (span 𝕜 {t})ᗮ := by
          refine iSup_le fun f => map_le_iff_le_comap.2 fun u _ => ?_
          rw [mem_comap, mem_orthogonal_singleton_iff_inner_left, hadj]
          have := hT (adj f) t ht
          rw [hTx, mem_bot] at this
          rw [this, inner_zero_right]
        exact mem_orthogonal_singleton_iff_inner_left.1 (hle hw)
      exact inner_self_eq_zero.1 (h t (hTU y ht))
    · right
      have hTle : T x ≤ U := (hTU x).trans hUU
      have hTS : T x ∈ S := ⟨hTle.trans hUW, hTx, orbit_le hT le_rfl x⟩
      have hTeq : T x = U := hTle.lt_or_eq.resolve_left (hmin _ hTS)
      exact le_antisymm hTU (orbit_le hT hTeq.ge)

/-- A family of finite-dimensional inner product spaces is at each object the orthogonal sum of
irreducible invariant families, only finitely many of which are nonzero there. -/
theorem exists_orthogonal_decomposition
    (comp : ∀ {x y z}, H y z → H x y → H x z)
    (hcomp : ∀ {x y z} (g : H y z) (f : H x y) v, act _ _ (comp g f) v = act _ _ g (act _ _ f v))
    (one : ∀ x, H x x) (hone : ∀ x v, act _ _ (one x) v = v)
    (adj : ∀ {x y}, H x y → H y x)
    (hadj : ∀ {x y} (f : H x y) v w, ⟪act _ _ f v, w⟫_𝕜 = ⟪v, act _ _ (adj f) w⟫_𝕜) :
    ∃ S : Set (∀ x, Submodule 𝕜 (V x)), (∀ W ∈ S, Irreducible act W) ∧
      (S.Pairwise fun W W' => ∀ x, W x ⟂ W' x) ∧
      (∀ x, ⨆ W : S, W.1 x = ⊤) ∧ ∀ x, {W | W ∈ S ∧ W x ≠ ⊥}.Finite := by
  let C : Set (Set (∀ x, Submodule 𝕜 (V x))) :=
    {S | (∀ W ∈ S, Irreducible act W) ∧ S.Pairwise fun W W' => ∀ x, W x ⟂ W' x}
  have hC : ∀ c ⊆ C, IsChain (· ⊆ ·) c → ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨fun W hW => ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hWs⟩ := hW
      exact (hc hs).1 W hWs
    · exact (Set.pairwise_sUnion hchain.directedOn).2 fun s hs => (hc hs).2
  obtain ⟨S, hS⟩ := zorn_subset C hC
  obtain ⟨hirr, horth⟩ := hS.prop
  have hsum : ∀ x, ⨆ W : S, W.1 x = ⊤ := by
    let T : ∀ x, Submodule 𝕜 (V x) := fun x => ⨆ W : S, W.1 x
    have hT : Invariant act T := Invariant.iSup fun W => (hirr W.1 W.2).2.1
    have hP : Invariant act fun x => (T x)ᗮ := hT.orthogonal @adj @hadj
    by_contra hne
    have hP0 : (fun x => (T x)ᗮ) ≠ ⊥ :=
      fun h => hne fun x => Submodule.orthogonal_eq_bot_iff.1 (congrFun h x)
    obtain ⟨U, hU, hUirr⟩ :=
      hP.exists_irreducible_le @comp @hcomp one hone @adj @hadj hP0
    have hUW : ∀ W ∈ S, ∀ x, W x ⟂ U x := fun W hW x =>
      ((isOrtho_orthogonal_right (T x)).mono_left (le_iSup (fun W : S => W.1 x) ⟨W, hW⟩)).mono_right
        (hU x)
    have hmem : U ∈ S := hS.le_of_ge
      (⟨by simpa [Set.forall_mem_insert] using And.intro hUirr hirr,
        Set.pairwise_insert.2 ⟨horth, fun W hW _ =>
          ⟨fun x => (hUW W hW x).symm, fun x => hUW W hW x⟩⟩⟩ :
        insert U S ∈ C) (Set.subset_insert U S) (Set.mem_insert U S)
    exact hUirr.1 (funext fun x => isOrtho_self.1 (hUW U hmem x))
  refine ⟨S, hirr, horth, hsum, fun x => ?_⟩
  have hind : iSupIndep fun W : S => W.1 x := by
    refine (OrthogonalFamily.of_pairwise fun W W' h => ?_).independent
    exact horth W.2 W'.2 (fun e => h (Subtype.ext e)) x
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  exact (hfin.image Subtype.val).subset fun W hW => ⟨⟨W, hW.1⟩, hW.2, rfl⟩

end StarFamily
