/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.FieldStep
import Canon.Lemmas.Subfactor.Connection.FlatCell
import Canon.Lemmas.Subfactor.Connection.FlatSector
import Canon.Lemmas.Subfactor.Connection.FlatUnique

/-!
# The morphisms of the sectors of two connections are the flat fields

For two biunitary connections `γ`, `γ'` of a connected graph `K` to itself, the flat fields from
`γ` to `γ'` are the morphisms of their sectors: `c ↦ flatMat γ γ' c` is a linear isomorphism
`Subfactor.Connection.flatEquivHom` of `Flat γ γ'` onto the morphisms `γ.toSect ⟶ γ'.toSect`.

It is injective because a flat field is determined by its values over one vertex.  It is
surjective because a morphism of sectors lies in some level `n` of the string algebra and is an
intertwiner at the levels `n`, `n + 1` and `n + 2`: it is given there by three fields `c`, `c₁`,
`c₂` on the pairs of parallel vertical edges with `c W = W' c₁` over the vertices of the parity
of `n` and `c₁ W = W' c₂` over the others, so that `c₂ = c` there, and `c` and `c₁` together are
a flat field.

## Main definitions

* `Subfactor.Connection.flatHom`, `Subfactor.Connection.flatEquivHom`.

## Main results

* `Subfactor.Connection.Flat.fieldMat_apply`: the matrix of a flat field at a level.
* `Subfactor.Connection.exists_field_of_mul_sector`: an intertwiner of the sectors, in a level, is
  the matrix of a field.
* `Subfactor.Connection.exists_flat_of_mul_sector`: an intertwiner of the sectors is the matrix
  of a flat field.
* `Subfactor.Connection.flatEquivHom_mat`.
-/

open Matrix CategoryTheory
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- Every vertex of the parity of `n` is the end point of a path of length `n`. -/
theorem Path.exists_last_eq (n : ℕ) (a : K.V) (h : K.start a ↔ Even n) :
    ∃ ζ : K.Path n, ζ.last = a := by
  induction n generalizing a with
  | zero => exact ⟨Path.ofVertex a (h.mpr Even.zero), rfl⟩
  | succ n ih =>
    obtain ⟨b, hab⟩ := K.exists_adj a
    have hb : K.start b ↔ Even n := by
      rw [K.start_iff_not (K.adj_symm hab), h, Nat.even_add_one, not_not]
    obtain ⟨ζ, hζ⟩ := ih b hb
    exact ⟨ζ.snoc a (hζ.symm ▸ K.adj_symm hab), Path.last_snoc _ _ _⟩

/-- The projection of an initial vertex is not zero. -/
theorem vertexProj_ne_zero {v : K.V} (hv : K.start v) : K.vertexProj v ≠ 0 := by
  intro h
  have h1 := K.tr_vertexProj hv
  rw [h, map_zero] at h1
  have h2 : (K.μ v / K.mass : ℝ) = 0 := by exact_mod_cast h1.symm
  exact (div_pos (K.μ_pos v) (K.mass_pos_of_start hv)).ne' h2

end StringGraph

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L}

/-- A matrix over the string algebra of `L` that intertwines the sectors of two connections, and
whose entries lie in the `n`-th level, is there the matrix `T' (1 ⊗ c) T⋆` of a field `c` on the
pairs of parallel vertical edges. -/
theorem exists_field_of_mul_sector (M : Matrix γ'.E γ.E L.Alg)
    (hcomm : ∀ x, M * γ.sector x = γ'.sector x * M) (hone : γ'.sector 1 * M = M) (n : ℕ)
    (ξ : γ'.E → γ.E → L.Level n) (hξ : ∀ f e, L.ofLevel n (ξ f e) = M f e) :
    ∃ c : Matrix γ'.E γ.E ℂ, (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) ∧
      ∀ f e η η', (ξ f e).1 η η' = fieldMat γ γ' n c (f, η) (e, η') := by
  -- the intertwining relation, in the level
  have hcomm' : ∀ (b : K.Level n) (f : γ'.E) (e : γ.E),
      ∑ e', ξ f e' * (⟨γ.transport n b.1 e' e, γ.transport_mem n b.1 e' e⟩ : L.Level n) =
        ∑ f', (⟨γ'.transport n b.1 f f', γ'.transport_mem n b.1 f f'⟩ : L.Level n) * ξ f' e := by
    intro b f e
    apply L.ofLevel_injective n
    rw [map_sum, map_sum]
    have h := congrFun (congrFun (hcomm (K.ofLevel n b)) f) e
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun e' _ => ?_)
      (h.trans (Finset.sum_congr rfl fun f' _ => ?_))
    · rw [map_mul, hξ, sector_ofLevel]
    · rw [map_mul, hξ, sector_ofLevel]
  -- the entries are cut down by the vertex projections
  have hone₁ : ∀ f e, L.startProj n (γ'.t f) * ξ f e = ξ f e := by
    intro f e
    apply L.ofLevel_injective n
    rw [map_mul, L.ofLevel_startProj, hξ]
    have h := congrFun (congrFun hone f) e
    rwa [sector_one, Matrix.diagonal_mul] at h
  have hone₂ : ∀ f e, ξ f e * L.startProj n (γ.t e) = ξ f e := by
    intro f e
    apply L.ofLevel_injective n
    rw [map_mul, L.ofLevel_startProj, hξ]
    have h : (M * γ.sector 1) f e = M f e := by rw [hcomm, hone]
    rwa [sector_one, Matrix.mul_diagonal] at h
  have hΞ : ∀ b : K.Level n, γ'.transportMat n b.1 *
        (Matrix.of fun (q : γ'.E × L.Path n) (q' : γ.E × L.Path n) => (ξ q.1 q'.1).1 q.2 q'.2) =
      (Matrix.of fun (q : γ'.E × L.Path n) (q' : γ.E × L.Path n) => (ξ q.1 q'.1).1 q.2 q'.2) *
        γ.transportMat n b.1 := by
    intro b
    ext q q'
    have h := congrArg (fun x : L.Level n => x.1 q.2 q'.2) (hcomm' b q.1 q'.1)
    simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply] at h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun f' _ => ?_) (h.symm.trans
      (Finset.sum_congr rfl fun e' _ => ?_))
    · exact (Matrix.mul_apply (M := γ'.transport n b.1 q.1 f') (N := (ξ f' q'.1).1)).symm
    · exact Matrix.mul_apply (M := (ξ q.1 e').1) (N := γ.transport n b.1 e' q'.1)
  obtain ⟨c, hc, h⟩ := exists_field_of_transportMat
    (Matrix.of fun (q : γ'.E × L.Path n) (q' : γ.E × L.Path n) => (ξ q.1 q'.1).1 q.2 q'.2) hΞ
    (fun q q' hq => by
      show (ξ q.1 q'.1).1 q.2 q'.2 = 0
      by_cases h1 : q.2.1 0 = γ'.t q.1
      · by_cases h2 : q'.2.1 0 = γ.t q'.1
        · exact (ξ q.1 q'.1).2 q.2 q'.2 fun h3 => hq ⟨h1, h2, h3⟩
        · rw [← hone₂ q.1 q'.1, StringGraph.mul_startProj_apply, if_neg h2]
      · rw [← hone₁ q.1 q'.1, StringGraph.startProj_mul_apply, if_neg h1])
  exact ⟨c, hc, fun f e η η' => congrFun (congrFun h (f, η)) (e, η')⟩

/-- The matrix of a flat field at a level: the field, cut down by the projection `startSupp`. -/
theorem Flat.fieldMat_eq {g : Matrix γ'.E γ.E ℂ} (hg : g ∈ Flat γ γ') (n : ℕ) :
    fieldMat γ γ' n g = (g ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) * γ.startSupp n := by
  rw [fieldMat, ← Flat.kronecker_mul_ampMat hg n, Matrix.mul_assoc,
    ampMat_mul_conjTranspose_ampMat]

/-- The entries of the matrix of a flat field at a level. -/
theorem Flat.fieldMat_apply {g : Matrix γ'.E γ.E ℂ} (hg : g ∈ Flat γ γ') (n : ℕ) (f : γ'.E)
    (e : γ.E) (η η' : L.Path n) :
    fieldMat γ γ' n g (f, η) (e, η') = if η = η' ∧ η.1 0 = γ.t e then g f e else 0 := by
  rw [Flat.fieldMat_eq hg, startSupp, Matrix.mul_diagonal, kronecker_apply, Matrix.one_apply]
  by_cases hη : η = η'
  · subst hη
    by_cases ht : γ.t e = η.1 0
    · rw [if_pos rfl, if_pos ht, if_pos ⟨rfl, ht.symm⟩, mul_one, mul_one]
    · rw [if_neg ht, mul_zero, if_neg fun hh => ht hh.2.symm]
  · rw [if_neg hη, mul_zero, zero_mul, if_neg fun hh => hη hh.1]

/-- The matrix of a field at the level `n` only depends on the field over the vertices of the
parity of `n`. -/
theorem fieldMat_congr {c c' : Matrix γ'.E γ.E ℂ} (n : ℕ)
    (h : ∀ f e, (K.start (γ.s e) ↔ Even n) → c f e = c' f e) :
    fieldMat γ γ' n c = fieldMat γ γ' n c' := by
  ext q q'
  rw [fieldMat_apply, fieldMat_apply]
  refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun f₁ _ =>
    Finset.sum_congr rfl fun e₁ _ => ?_
  by_cases hs : γ.s e₁ = ζ.last
  · rw [h f₁ e₁ (hs ▸ ζ.start_last_iff)]
  · rw [γ.amp_eq_zero_of_s_ne hs, map_zero, mul_zero, mul_zero]

/-- A matrix over the string algebra of `L` that intertwines the sectors of two connections is
the matrix of a flat field. -/
theorem exists_flat_of_mul_sector (M : Matrix γ'.E γ.E L.Alg)
    (hcomm : ∀ x, M * γ.sector x = γ'.sector x * M) (hone : γ'.sector 1 * M = M) :
    ∃ g ∈ Flat γ γ', M = flatMat γ γ' g := by
  classical
  -- a level that holds all the entries
  obtain ⟨N, hN⟩ : ∃ N, ∀ (f : γ'.E) (e : γ.E), M f e ∈ L.level N := by
    choose k hk using fun p : γ'.E × γ.E => L.exists_mem_level (M p.1 p.2)
    exact ⟨Finset.univ.sup k, fun f e =>
      L.level_mono (Finset.le_sup (Finset.mem_univ (f, e))) (hk (f, e))⟩
  choose ξ₀ hξ₀ using fun (f : γ'.E) (e : γ.E) => StringGraph.mem_level_iff.mp (hN f e)
  have hξ₁ : ∀ f e, L.ofLevel (N + 1) (L.inclSucc N (ξ₀ f e)) = M f e := fun f e => by
    rw [L.ofLevel_inclSucc, hξ₀]
  have hξ₂ : ∀ f e, L.ofLevel (N + 1 + 1) (L.inclSucc (N + 1) (L.inclSucc N (ξ₀ f e))) =
      M f e := fun f e => by rw [L.ofLevel_inclSucc, hξ₁]
  -- the fields of the three levels
  obtain ⟨c₀, hc₀, h₀⟩ := exists_field_of_mul_sector M hcomm hone N ξ₀ hξ₀
  obtain ⟨c₁, hc₁, h₁⟩ := exists_field_of_mul_sector M hcomm hone (N + 1) _ hξ₁
  obtain ⟨c₂, hc₂, h₂⟩ := exists_field_of_mul_sector M hcomm hone (N + 1 + 1) _ hξ₂
  have h01 : ∀ (f : γ'.E) (e : γ.E) (η η' : L.Path (N + 1)),
      fieldMat γ γ' (N + 1) c₁ (f, η) (e, η') =
        if η.last = η'.last then fieldMat γ γ' N c₀ (f, η.init) (e, η'.init) else 0 := by
    intro f e η η'
    rw [← h₁, ← h₀]
    exact L.inclSucc_apply N (ξ₀ f e) η η'
  have h12 : ∀ (f : γ'.E) (e : γ.E) (η η' : L.Path (N + 1 + 1)),
      fieldMat γ γ' (N + 1 + 1) c₂ (f, η) (e, η') =
        if η.last = η'.last then fieldMat γ γ' (N + 1) c₁ (f, η.init) (e, η'.init) else 0 := by
    intro f e η η'
    rw [← h₂, ← h₁]
    exact L.inclSucc_apply (N + 1) (L.inclSucc N (ξ₀ f e)) η η'
  -- the two steps
  have hA : ∀ f, (K.start (γ'.s f) ↔ Even N) →
      ∀ e', ∑ e, c₀ f e * γ.W e e' = ∑ f', γ'.W f f' * c₁ f' e' := by
    intro f hf e'
    obtain ⟨ζ₀, hζ₀⟩ := StringGraph.Path.exists_last_eq K N (γ'.s f) hf
    exact sum_mul_W_eq_of_fieldMat_succ hc₀ hc₁ h01 ζ₀ hζ₀.symm e'
  have hB : ∀ f, ¬ (K.start (γ'.s f) ↔ Even N) →
      ∀ e', ∑ e, c₁ f e * γ.W e e' = ∑ f', γ'.W f f' * c₂ f' e' := by
    intro f hf e'
    have hf' : K.start (γ'.s f) ↔ Even (N + 1) := by
      rw [Nat.even_add_one]
      tauto
    obtain ⟨ζ₁, hζ₁⟩ := StringGraph.Path.exists_last_eq K (N + 1) (γ'.s f) hf'
    exact sum_mul_W_eq_of_fieldMat_succ hc₁ hc₂ h12 ζ₁ hζ₁.symm e'
  have hP : ∀ a b, K.adj a b → ((K.start a ↔ Even N) ↔ ¬ (K.start b ↔ Even N)) := by
    intro a b hab
    rw [K.start_iff_not hab]
    tauto
  obtain ⟨-, hg⟩ := Flat.ite_mem_of_steps (fun a => K.start a ↔ Even N) hP hc₀ hc₁ hc₂ hA hB
  refine ⟨_, hg, ?_⟩
  -- the morphism is the matrix of this flat field
  ext f e
  rw [← hξ₀ f e, flatMat_apply, ← L.ofLevel_startProj N, ← map_smul]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  rw [h₀, fieldMat_congr N (c' := Matrix.of fun f e =>
    if (K.start (γ.s e) ↔ Even N) then c₀ f e else c₁ f e)
    (fun f e he => (if_pos he).symm), Flat.fieldMat_apply hg]
  change _ = (Matrix.of fun f e => if (K.start (γ.s e) ↔ Even N) then c₀ f e else c₁ f e) f e *
    (L.startProj N (γ.t e)).1 η η'
  rw [StringGraph.startProj_apply, mul_ite, mul_one, mul_zero]

variable {γ γ' : Connection K K}

/-- The morphism of sectors of a flat field. -/
noncomputable def flatHom (γ γ' : Connection K K) : Flat γ γ' →ₗ[ℂ] (γ.toSect ⟶ γ'.toSect) where
  toFun c := ⟨flatMat γ γ' c.1, fun x => flatMat_mul_sector c.2 x, sector_one_mul_flatMat c.2⟩
  map_add' c c' := Sect.hom_ext <| by
    ext f e
    change (c.1 f e + c'.1 f e) • K.vertexProj (γ.t e) =
      c.1 f e • K.vertexProj (γ.t e) + c'.1 f e • K.vertexProj (γ.t e)
    rw [add_smul]
  map_smul' a c := Sect.hom_ext <| by
    ext f e
    change (a * c.1 f e) • K.vertexProj (γ.t e) = a • c.1 f e • K.vertexProj (γ.t e)
    rw [mul_smul]

/-- On a connected graph a flat field is determined by its morphism of sectors. -/
theorem flatHom_injective (hK : K.IsConnected) (γ γ' : Connection K K) :
    Function.Injective (flatHom γ γ') := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  have hmat : flatMat γ γ' c.1 = 0 := congrArg Sect.Hom.mat hc0
  have h0 : ∀ f e, K.start (γ.s e) → c.1 f e = 0 := by
    intro f e hs
    have h1 := congrFun (congrFun hmat f) e
    rw [flatMat_apply] at h1
    exact (smul_eq_zero.mp h1).resolve_right
      (K.vertexProj_ne_zero ((γ.start_iff e).mp hs))
  refine Subtype.ext ?_
  by_cases hne : Nonempty γ.E
  · obtain ⟨e₀⟩ := hne
    obtain ⟨b, hb⟩ := K.exists_adj (γ.s e₀)
    by_cases hs : K.start (γ.s e₀)
    · exact Flat.eq_zero_of_forall hK c.2 (γ.s e₀) fun f e he => h0 f e (he ▸ hs)
    · have hb' : K.start b := by
        by_contra hb'
        exact hs ((K.start_iff_not hb).mpr hb')
      exact Flat.eq_zero_of_forall hK c.2 b fun f e he => h0 f e (he ▸ hb')
  · ext f e
    exact absurd ⟨e⟩ hne

/-- Every morphism of the sectors of two connections comes from a flat field. -/
theorem flatHom_surjective (γ γ' : Connection K K) : Function.Surjective (flatHom γ γ') := by
  intro m
  obtain ⟨g, hg, hm⟩ := exists_flat_of_mul_sector m.mat m.comm m.one_mul
  exact ⟨⟨g, hg⟩, Sect.hom_ext hm.symm⟩

/-- The morphisms of the sectors of two connections are the flat fields. -/
noncomputable def flatEquivHom (hK : K.IsConnected) (γ γ' : Connection K K) :
    Flat γ γ' ≃ₗ[ℂ] (γ.toSect ⟶ γ'.toSect) :=
  LinearEquiv.ofBijective (flatHom γ γ') ⟨flatHom_injective hK γ γ', flatHom_surjective γ γ'⟩

/-- The matrix of the morphism of sectors of a flat field is the matrix of the field. -/
theorem flatEquivHom_mat (hK : K.IsConnected) (γ γ' : Connection K K) (c : Flat γ γ') :
    (flatEquivHom hK γ γ' c).mat = flatMat γ γ' c.1 :=
  rfl

end Connection

end Subfactor
