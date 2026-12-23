import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.Lemmas.StableHomotopy.FundamentalLoops

/-!
# The Thom spectrum over a point is a sphere spectrum

For a group `Γ` acting transitively on a set `P`, the Stiefel–Borel spaces of frames of no
vectors are points, and the Thom spaces `Thom(X_q; ℝ^q)` of `StiefelThom.spectrum ρ P c 0` are
the discs `D^q` with their boundaries collapsed.  The structure maps take the cube `I^q` onto
`D^q`, injectively in the interior, so that the spectrum has fundamental loops: it is a sphere
spectrum.  In particular its `π_0` is not trivial and it corepresents `π_0` on the homotopy
category of spectra.
-/

open Matrix
open scoped unitInterval

namespace StiefelThom

section Basic

variable {Γ : Type} [Group Γ] {n m : ℕ} {P : Type} {c : Bool} {q : ℕ}
  {ρ : Γ →* orthogonalGroup (Fin m) ℝ} [MulAction Γ P]

/-- Every point of the Thom space is the class of a point of the disc bundle or the base
point. -/
theorem Space.exists_mk_or_eq_base (z : Space ρ P c n q) :
    (∃ x, Space.mk ρ x = z) ∨ z = Space.base ρ := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr rfl

/-- Two points of the disc bundle have the same class in the Thom space exactly when both have
vectors of length one or they lie in one orbit. -/
theorem Space.mk_eq_mk_iff {x y : Disc P c q n m} :
    Space.mk ρ x = Space.mk ρ y ↔
      (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨ ∃ γ : Γ, Disc.smul ρ γ x = y := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨γ, Sum.inl.inj e⟩
  · rintro (e | ⟨γ, rfl⟩)
    · exact (Space.mk_eq_base e.1).trans (Space.mk_eq_base e.2).symm
    · exact (Space.mk_smul γ x).symm

/-- A point of the disc bundle represents the base point of the Thom space exactly when its
vector has length one. -/
theorem Space.mk_eq_base_iff {x : Disc P c q n m} :
    Space.mk ρ x = Space.base ρ ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact e.1
    · exact absurd e (by simp)
  · exact Space.mk_eq_base

end Basic

section snoc

variable {q n : ℕ}

/-- A family indexed by the coordinates of `ℝ^{(q+1)+n}` is the family of its restriction to the
coordinates of `ℝ^{q+n}` and its value at the new coordinate. -/
theorem snoc_eta {α : Type*} (v : Fin (q + 1) ⊕ Fin n → α) :
    snoc (fun i => v (Sum.map Fin.castSucc id i)) (v (Sum.inl (Fin.last q))) = v := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · rfl

/-- A family with a value at the new coordinate determines both. -/
theorem snoc_injective {α : Type*} {f g : Fin q ⊕ Fin n → α} {a b : α}
    (h : snoc f a = snoc g b) : f = g ∧ a = b := by
  refine ⟨funext fun i => ?_, ?_⟩
  · have := congrFun h (Sum.map Fin.castSucc id i)
    rwa [snoc_map, snoc_map] at this
  · have := congrFun h (Sum.inl (Fin.last q))
    rwa [snoc_inl_last, snoc_inl_last] at this

end snoc

section Point

variable {P : Type} {c : Bool}

/-- The point `(p, ∅, 0)` of the disc bundle of frames of no vectors of `ℝ⁰`. -/
def Disc.origin (p : P) (c : Bool) : Disc P c 0 0 0 :=
  ⟨(p, 0, 0), Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, by simp⟩

/-- The point of the disc `D^q` over `p` that the iterated structure maps assign to a point of
the cube `I^q`: for `q = 0` the origin of `ℝ⁰`, and `(t, u) ↦ (√(1 - s²) v(u), s)` with
`s = 2 t - 1` from `q` to `q + 1`. -/
noncomputable def Disc.ofCube (p : P) (c : Bool) : ∀ q : ℕ, (Fin q → I) → Disc P c q 0 0
  | 0, _ => Disc.origin p c
  | q + 1, u => Disc.raise (u 0) (Disc.ofCube p c q fun i => u i.succ)

/-- The point assigned to a point `(t, u)` of the cube `I^{q+1}` is the point assigned to `u`,
raised to the height `2 t - 1`. -/
theorem Disc.ofCube_succ (p : P) (c : Bool) (q : ℕ) (u : Fin (q + 1) → I) :
    Disc.ofCube p c (q + 1) u = Disc.raise (u 0) (Disc.ofCube p c q fun i => u i.succ) :=
  rfl

/-- The points assigned to the points of the cube lie over `p`. -/
theorem Disc.ofCube_fst (p : P) (c : Bool) (q : ℕ) (u : Fin q → I) :
    (Disc.ofCube p c q u).1.1 = p := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih _

/-- The vector of a raised point. -/
theorem Disc.raise_vector {q n m : ℕ} (t : I) (x : Disc P c q n m) :
    (Disc.raise t x).1.2.2 =
      snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) :=
  rfl

/-- The height `2 t - 1` has square one exactly at the end points of the interval. -/
theorem sq_two_mul_sub_one_eq_one_iff (t : I) : (2 * (t : ℝ) - 1) ^ 2 = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have h' : (t : ℝ) * ((t : ℝ) - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (by simpa using sub_eq_zero.1 h1))
  · rintro (rfl | rfl) <;> norm_num

/-- The point assigned to a point of the cube has a vector of length one exactly when the point
lies on the boundary of the cube. -/
theorem Disc.ofCube_dotProduct_eq_one_iff (p : P) (c : Bool) (q : ℕ) (u : Fin q → I) :
    (Disc.ofCube p c q u).1.2.2 ⬝ᵥ (Disc.ofCube p c q u).1.2.2 = 1 ↔
      u ∈ Cube.boundary (Fin q) := by
  induction q with
  | zero =>
    refine ⟨fun h => ?_, fun ⟨i, _⟩ => i.elim0⟩
    have h0 : (Disc.ofCube p c 0 u).1.2.2 ⬝ᵥ (Disc.ofCube p c 0 u).1.2.2 = 0 := by
      simp [Disc.ofCube, Disc.origin]
    rw [h0] at h
    exact absurd h zero_ne_one
  | succ q ih =>
    rw [Disc.ofCube_succ, Disc.raise_dotProduct]
    have key : (1 - (2 * (u 0 : ℝ) - 1) ^ 2) *
        ((Disc.ofCube p c q fun i => u i.succ).1.2.2 ⬝ᵥ
          (Disc.ofCube p c q fun i => u i.succ).1.2.2) + (2 * (u 0 : ℝ) - 1) ^ 2 = 1 ↔
        (2 * (u 0 : ℝ) - 1) ^ 2 = 1 ∨ (Disc.ofCube p c q fun i => u i.succ).1.2.2 ⬝ᵥ
          (Disc.ofCube p c q fun i => u i.succ).1.2.2 = 1 := by
      constructor
      · intro h
        have h' : ((2 * (u 0 : ℝ) - 1) ^ 2 - 1) *
            ((Disc.ofCube p c q fun i => u i.succ).1.2.2 ⬝ᵥ
              (Disc.ofCube p c q fun i => u i.succ).1.2.2 - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 h' with h1 | h1
        · exact Or.inl (sub_eq_zero.1 h1)
        · exact Or.inr (sub_eq_zero.1 h1)
      · rintro (h | h) <;> rw [h] <;> ring
    rw [key, sq_two_mul_sub_one_eq_one_iff, ih]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, h⟩
      induction i using Fin.cases with
      | zero => exact Or.inl h
      | succ i => exact Or.inr ⟨i, h⟩

/-- Two points of the cube to which the same vector is assigned are equal or both lie on the
boundary of the cube. -/
theorem Disc.eq_of_ofCube_vector_eq (p p' : P) (c : Bool) (q : ℕ) (u u' : Fin q → I)
    (h : (Disc.ofCube p c q u).1.2.2 = (Disc.ofCube p' c q u').1.2.2) :
    (u ∈ Cube.boundary (Fin q) ∧ u' ∈ Cube.boundary (Fin q)) ∨ u = u' := by
  induction q with
  | zero => exact Or.inr (Subsingleton.elim _ _)
  | succ q ih =>
    rw [Disc.ofCube_succ, Disc.ofCube_succ, Disc.raise_vector, Disc.raise_vector] at h
    obtain ⟨hv, hs⟩ := snoc_injective h
    have h0 : u 0 = u' 0 := Subtype.ext (by linarith)
    by_cases hb : u 0 = 0 ∨ u 0 = 1
    · exact Or.inl ⟨⟨0, hb⟩, ⟨0, h0 ▸ hb⟩⟩
    · have hpos : (2 * (u 0 : ℝ) - 1) ^ 2 ≠ 1 := fun e =>
        hb ((sq_two_mul_sub_one_eq_one_iff (u 0)).1 e)
      have hlt : 0 < 1 - (2 * (u 0 : ℝ) - 1) ^ 2 := by
        have := (u 0).2.1
        have := (u 0).2.2
        rcases lt_or_gt_of_ne hpos with h1 | h1
        · linarith
        · nlinarith
      have hne : √(1 - (2 * (u 0 : ℝ) - 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hlt).ne'
      rw [← h0] at hv
      have hv' : (Disc.ofCube p c q fun i => u i.succ).1.2.2 =
          (Disc.ofCube p' c q fun i => u' i.succ).1.2.2 :=
        funext fun i => mul_left_cancel₀ hne (congrFun hv i)
      rcases ih _ _ hv' with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | e
      · exact Or.inl ⟨⟨i.succ, hi⟩, ⟨j.succ, hj⟩⟩
      · refine Or.inr (funext fun i => ?_)
        induction i using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun e i

/-- Every vector of length at most one is assigned to a point of the cube. -/
theorem Disc.exists_ofCube_vector_eq (p : P) (c : Bool) (q : ℕ) (v : Fin q ⊕ Fin 0 → ℝ)
    (hv : v ⬝ᵥ v ≤ 1) : ∃ u : Fin q → I, (Disc.ofCube p c q u).1.2.2 = v := by
  induction q with
  | zero => exact ⟨fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ q ih =>
    obtain ⟨w, s, rfl⟩ : ∃ (w : Fin q ⊕ Fin 0 → ℝ) (s : ℝ), snoc w s = v := ⟨_, _, snoc_eta v⟩
    rw [snoc_dotProduct] at hv
    have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    have hs : s ^ 2 ≤ 1 := by nlinarith
    have hs1 : -1 ≤ s ∧ s ≤ 1 := abs_le.1 ((sq_le_one_iff_abs_le_one s).1 hs)
    let t : I := ⟨(s + 1) / 2, by constructor <;> linarith [hs1.1, hs1.2]⟩
    have ht : 2 * (t : ℝ) - 1 = s := by simp only [t]; ring
    by_cases h1 : s ^ 2 = 1
    · have hw : w = 0 := dotProduct_self_eq_zero.1 (le_antisymm (by nlinarith) hw0)
      refine ⟨Fin.cons t fun _ => 0, ?_⟩
      rw [Disc.ofCube_succ, Disc.raise_vector]
      simp only [Fin.cons_zero, ht, h1, sub_self, Real.sqrt_zero, zero_mul, hw]
      rfl
    · have hlt : 0 < 1 - s ^ 2 := lt_of_le_of_ne (by linarith) (fun e => h1 (by linarith))
      have hne : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hlt).ne'
      obtain ⟨u, hu⟩ := ih ((√(1 - s ^ 2))⁻¹ • w) (by
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← mul_inv, Real.mul_self_sqrt hlt.le]
        rw [inv_mul_le_iff₀ hlt]
        nlinarith)
      refine ⟨Fin.cons t u, ?_⟩
      rw [Disc.ofCube_succ, Disc.raise_vector]
      simp only [Fin.cons_zero, Fin.cons_succ, ht, hu]
      congr 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

variable {Γ : Type} [Group Γ] (ρ : Γ →* orthogonalGroup (Fin 0) ℝ) [MulAction Γ P]
  [MulAction.IsPretransitive Γ P]

/-- For a transitive action and frames of no vectors, two points of the disc bundle with the
same vector lie in one orbit. -/
theorem Disc.exists_smul_eq_of_vector_eq {q : ℕ} {x y : Disc P c q 0 0}
    (h : x.1.2.2 = y.1.2.2) : ∃ γ : Γ, Disc.smul ρ γ x = y := by
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ x.1.1 y.1.1
  exact ⟨γ, Subtype.ext (Prod.ext hγ (Prod.ext (Subsingleton.elim _ _) h))⟩

/-- The Thom spaces over the orbit space of a transitive action, for frames of no vectors, are
Hausdorff: the map `[p, ∅, v] ↦ ((1 - |v|²) v, |v|²)` is a continuous injection into
`ℝ^q × ℝ`. -/
theorem Space.t2Space_of_isPretransitive [TopologicalSpace P] (q : ℕ) :
    T2Space (Space ρ P c 0 q) := by
  let g : Disc P c q 0 0 ⊕ Unit → (Fin q ⊕ Fin 0 → ℝ) × ℝ :=
    Sum.elim (fun x => ((1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2)) fun _ => (0, 1)
  have hvec : Continuous fun x : Disc P c q 0 0 => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hdot : Continuous fun x : Disc P c q 0 0 => x.1.2.2 ⬝ᵥ x.1.2.2 :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hvec).mul ((continuous_apply i).comp hvec)
  have hg : Continuous g :=
    Continuous.sumElim (((continuous_const.sub hdot).smul hvec).prodMk hdot) continuous_const
  have hcoll : ∀ a : Disc P c q 0 0 ⊕ Unit, IsCollapsed a → g a = (0, 1) := by
    rintro (x | u) ha
    · have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := ha
      simp only [g, Sum.elim_inl, hx, sub_self, zero_smul]
    · rfl
  have hresp : ∀ a b : Disc P c q 0 0 ⊕ Unit, (setoid ρ P c 0 q) a b → g a = g b := by
    rintro a b (⟨ha, hb⟩ | ⟨γ, rfl⟩)
    · rw [hcoll a ha, hcoll b hb]
    · rcases a with x | u <;> rfl
  have hinv : ∀ a : Disc P c q 0 0 ⊕ Unit, (g a).2 = 1 → IsCollapsed a := by
    rintro (x | u) ha
    · exact ha
    · trivial
  refine T2Space.of_injective_continuous (f := Quotient.lift g hresp) ?_ (hg.quotient_lift hresp)
  intro z z' h
  induction z using Quotient.inductionOn with
  | _ a =>
    induction z' using Quotient.inductionOn with
    | _ b =>
      change g a = g b at h
      by_cases ha : (g a).2 = 1
      · exact Quotient.sound (Or.inl ⟨hinv a ha, hinv b (h ▸ ha)⟩)
      · rcases a with x | u
        · rcases b with y | u
          · have h2 : x.1.2.2 ⬝ᵥ x.1.2.2 = y.1.2.2 ⬝ᵥ y.1.2.2 := congrArg Prod.snd h
            have h1 : (1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2 =
                (1 - x.1.2.2 ⬝ᵥ x.1.2.2) • y.1.2.2 :=
              (congrArg Prod.fst h).trans (congrArg (fun r : ℝ => (1 - r) • y.1.2.2) h2.symm)
            have hne : 1 - x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 0 := fun e => ha (sub_eq_zero.1 e).symm
            obtain ⟨γ, hγ⟩ := Disc.exists_smul_eq_of_vector_eq ρ (smul_right_injective _ hne h1)
            exact Quotient.sound (Or.inr ⟨γ, congrArg Sum.inl hγ⟩)
          · exact absurd (congrArg Prod.snd h) ha
        · exact absurd rfl ha

variable [TopologicalSpace P]

/-- The loops `I^q → Thom(X_q; ℝ^q)` of the Thom spectrum with frames of no vectors through a
point `p` of `P`: the point `[p, ∅, 0]` for `q = 0`, and the suspension of the previous loop
from `q` to `q + 1`. -/
noncomputable def thomLoop (p : P) (c : Bool) :
    ∀ q : ℕ, GenLoop (Fin q) ((spectrum ρ P c 0).space q) ((spectrum ρ P c 0).base q)
  | 0 => ⟨ContinuousMap.const _ (Space.mk ρ (Disc.origin p c)), fun _ ⟨i, _⟩ => i.elim0⟩
  | q + 1 => (spectrum ρ P c 0).suspendLoop q q (thomLoop p c q)

omit [MulAction.IsPretransitive Γ P] in
/-- The loops of the Thom spectrum send a point of the cube to the class of the point of the
disc assigned to it. -/
theorem thomLoop_apply (p : P) (c : Bool) (q : ℕ) (u : Fin q → I) :
    thomLoop ρ p c q u = Space.mk ρ (Disc.ofCube p c q u) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change Space.structFun ρ (u 0, thomLoop ρ p c q fun i => u i.succ) = _
    rw [ih]
    rfl

/-- The Thom spectrum of the bundle `ℝ^q` over the orbit space of a transitive action, a point,
has fundamental loops: its `q`-th space is the disc `D^q` with its boundary collapsed, onto
which the iterated structure maps take the cube `I^q`, injectively in the interior. -/
noncomputable def thomFundamentalLoops (p : P) (c : Bool) :
    SequentialSpectrum.FundamentalLoops (spectrum ρ P c 0) where
  loop := thomLoop ρ p c
  suspendLoop_loop _ := rfl
  t2Space q _ := Space.t2Space_of_isPretransitive ρ q
  surjective q hq z := by
    rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
    · obtain ⟨u, hu⟩ := Disc.exists_ofCube_vector_eq p c q x.1.2.2 x.2.2.2
      obtain ⟨γ, rfl⟩ := Disc.exists_smul_eq_of_vector_eq ρ hu
      exact ⟨u, (thomLoop_apply ρ p c q u).trans (Space.mk_smul γ _).symm⟩
    · exact ⟨fun _ => 0, (thomLoop ρ p c q).2 _ ⟨⟨0, hq⟩, Or.inl rfl⟩⟩
  eq_of_loop_eq q v v' h := by
    rw [thomLoop_apply, thomLoop_apply] at h
    rcases Space.mk_eq_mk_iff.1 h with ⟨h1, h2⟩ | ⟨γ, h⟩
    · exact Or.inl ⟨(Disc.ofCube_dotProduct_eq_one_iff p c q v).1 h1,
        (Disc.ofCube_dotProduct_eq_one_iff p c q v').1 h2⟩
    · exact Disc.eq_of_ofCube_vector_eq p p c q v v' (congrArg (fun x => x.1.2.2) h)

end Point

section Collapse

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] [MulAction Γ P] [MulAction Γ' P']
  {ρ : Γ →* orthogonalGroup (Fin 0) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin 0) ℝ} {φ : Γ →* Γ'}

omit [Group Γ] [Group Γ'] [TopologicalSpace P] [TopologicalSpace P'] [MulAction Γ P]
  [MulAction Γ' P'] in
/-- A map of `P` takes the points assigned to the cube over `p` to those over its image. -/
theorem Disc.map_ofCube (f : P → P') (p : P) (c : Bool) (q : ℕ) (u : Fin q → I) :
    Disc.map f (Disc.ofCube p c q u) = Disc.ofCube (f p) c q u := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Disc.ofCube_succ, Disc.map_raise, ih, Disc.ofCube_succ]

/-- A map of Thom spectra over an equivariant map `f` takes the loops through a point `p` to the
loops through `f p`. -/
theorem spectrumMap_mapLoop_thomLoop (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) (c : Bool) (p : P) (q : ℕ) :
    (spectrumMap hρ hf hfc c : spectrum ρ P c 0 ⟶ spectrum ρ' P' c 0).mapLoop q
      (thomLoop ρ p c q) = thomLoop ρ' (f p) c q :=
  GenLoop.ext _ _ fun u => by
    rw [SequentialSpectrum.Hom.mapLoop_apply, thomLoop_apply, thomLoop_apply, ← Disc.map_ofCube]
    rfl

variable (ρ) in
/-- The class in `π_0` of the Thom spectrum of the bundle `ℝ^q` of the loops through a point
`p` of `P`: the inclusion of a point in the orbit space, seen as an element of the zeroth stable
homotopy group of the orbit space with a base point added. -/
noncomputable def thomUnit (p : P) (c : Bool) : (spectrum ρ P c 0).homotopyGroup 0 :=
  (spectrum ρ P c 0).homotopyGroupOf 0 0 (Quotient.mk _ (thomLoop ρ p c 2))

/-- A map of Thom spectra over an equivariant map `f` takes the class of a point `p` to the
class of `f p`. -/
theorem homotopyGroupMap_spectrumMap_thomUnit (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) (c : Bool) (p : P) :
    (spectrumMap hρ hf hfc c : spectrum ρ P c 0 ⟶ spectrum ρ' P' c 0).homotopyGroupMap 0
      (thomUnit ρ p c) = thomUnit ρ' (f p) c :=
  congrArg ((spectrum ρ' P' c 0).homotopyGroupOf 0 0)
    (congrArg (Quotient.mk _) (spectrumMap_mapLoop_thomLoop hρ hf hfc c p 2))

variable (ρ) in
/-- The class of a point in `π_0` of the Thom spectrum of the bundle `ℝ^q` is not trivial: the
collapse of `P` to a point takes it to the fundamental class of a sphere spectrum. -/
theorem thomUnit_ne_one (p : P) (c : Bool) : thomUnit ρ p c ≠ 1 := by
  intro h
  have : MulAction.IsPretransitive Γ Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  have key := homotopyGroupMap_spectrumMap_thomUnit (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ)
    (fun _ => rfl) (f := fun _ : P => ()) (fun _ _ => rfl) continuous_const c p
  rw [h, map_one] at key
  exact (thomFundamentalLoops ρ () c).unit_ne_one key.symm

variable (ρ) in
/-- The group `π_0` of the Thom spectrum of the bundle `ℝ^q` over the orbit space of a nonempty
space is not trivial. -/
theorem nontrivial_homotopyGroup_spectrum [Nonempty P] (c : Bool) :
    Nontrivial ((spectrum ρ P c 0).homotopyGroup 0) :=
  ⟨⟨_, 1, thomUnit_ne_one ρ (Classical.arbitrary P) c⟩⟩

end Collapse

end StiefelThom

/-- The group `π_0` of the Madsen–Tillmann spectrum `Σ⁰ MTH` of a topological group `H` with its
homomorphism to `O(0)` is not trivial: this spectrum is the suspension spectrum of `BH` with a
base point added. -/
theorem SequentialSpectrum.nontrivial_homotopyGroup_madsenTillmannSuspension {H : Type}
    [Group H] [TopologicalSpace H] (ρ : H →ₜ* orthogonalGroup (Fin 0) ℝ) :
    Nontrivial ((SequentialSpectrum.madsenTillmannSuspension ρ).homotopyGroup 0) :=
  haveI : Nonempty (MilnorJoin H) := ⟨MilnorJoin.vertex 1⟩
  StiefelThom.nontrivial_homotopyGroup_spectrum _ true
