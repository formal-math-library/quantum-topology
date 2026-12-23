import Canon.Lemmas.Soergel.Rasmussen.Bigraded
import Canon.Lemmas.Soergel.Rasmussen.PageTwo
import Canon.Lemmas.Soergel.KoszulChain

/-!
# The page-two criterion for chain maps between Koszul complexes

For a balanced complex `M` of graded bimodules the bigraded filtered complex `M.rasBFC` is
filtered by twice the Hochschild degree, and the term `E_2` of its spectral sequence at the
filtration degree `2 c` is the triply graded homology of Hochschild degree `c`; the terms at the
odd degrees vanish. A homogeneous chain map between the Koszul complexes of two balanced
complexes, possibly over polynomial rings in different numbers of variables, that commutes with
the exterior multiplication by the operators `π_i` and with the signed differentials induces a
map of bigraded filtered complexes. If it induces isomorphisms on triply graded homology, the
induced map is an isomorphism on the second page.

* `Soergel.BimoduleComplex.tripleCycles`, `tripleBoundaries`: the Koszul cycles that represent
  the classes, and the zero class, of the triply graded homology.
* `Soergel.BimoduleComplex.ChainHom.IsTripleIso`: isomorphisms on triply graded homology, on
  representatives; `ChainHom.isTripleIso_of_bijective`: the criterion by Hochschild homology.
* `Soergel.BimoduleComplex.ChainHom.toBFCHom`: the induced map of bigraded filtered complexes.
* `Soergel.BimoduleComplex.ChainHom.isPageIso_two_toBFCHom`, `ChainHom.e2Equiv_rasBFC`: the
  page-two criterion.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

open KhovanovRozansky.Rasmussen

variable {k : Type} [CommRing k] {n n' : ℕ}

/-- The Koszul cycles of tridegree `(i, p, b)` whose image under the differential of the complex
is a Koszul boundary: they represent the classes of the triply graded homology. -/
def tripleCycles (M : BimoduleComplex k n) (i p b : ℤ) :
    Submodule k (Finset (Fin n) → M.carrier) :=
  M.hochschildCycles i p b ⊓ (M.hochschildBoundaries i p (b + 1)).comap M.vert

/-- The Koszul cycles of tridegree `(i, p, b)` that represent the zero class of the triply
graded homology: the sums of a Koszul boundary and of the image under the differential of the
complex of a Koszul cycle. -/
def tripleBoundaries (M : BimoduleComplex k n) (i p b : ℤ) :
    Submodule k (Finset (Fin n) → M.carrier) :=
  M.hochschildBoundaries i p b ⊔ (M.hochschildCycles i p (b - 1)).map M.vert

/-- A homogeneous chain map between Koszul complexes induces isomorphisms on triply graded
homology, stated on representatives: a cycle whose image is trivial is trivial, and every cycle
of the target is the image of a cycle up to a trivial one. -/
structure ChainHom.IsTripleIso {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) : Prop where
  inj : ∀ (i p b : ℤ) (f : Finset (Fin n) → M.carrier), f ∈ M.tripleCycles i p b →
    Φ.toFun f ∈ M'.tripleBoundaries (i + i₀) (p + p₀) (b + b₀) → f ∈ M.tripleBoundaries i p b
  surj : ∀ (i p b : ℤ) (g : Finset (Fin n') → M'.carrier),
    g ∈ M'.tripleCycles (i + i₀) (p + p₀) (b + b₀) →
    ∃ f ∈ M.tripleCycles i p b, g - Φ.toFun f ∈ M'.tripleBoundaries (i + i₀) (p + p₀) (b + b₀)

/-! ### Homogeneous chain maps and the pieces of the chains -/

/-- A chain of a piece of the chains is the sum of its components in the Hochschild degrees
from `0` to the number of variables. -/
theorem eq_sum_chainComp_of_mem_chainPiece (M : BimoduleComplex k n) (N : ℕ) {t u q : ℤ}
    {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.chainPiece N t u q) :
    f = ∑ c ∈ Finset.range (n + 1),
      M.chainComp (c : ℤ) (u + 2 * (N : ℤ) * (c : ℤ)) (t - (c : ℤ)) f := by
  funext I
  rw [Finset.sum_apply]
  have hI : I.card ∈ Finset.range (n + 1) := by
    have : I.card ≤ n := by simpa using Finset.card_le_univ I
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem I.card hI]
  · rw [M.chainComp_of_mem_chainPiece N rfl (by ring) hf, if_pos rfl]
  · intro c _ hc
    rw [M.chainComp_of_mem_chainPiece N rfl (by ring) hf, if_neg]
    exact fun h => hc (by exact_mod_cast h.symm)

/-- G2-1. A homogeneous chain map maps the pieces of the chains into the pieces: a chain of
`chainPiece N t u q` is the sum of its parts on the sets of `c` elements, which lie in
`koszulChains c (u + 2 N c) (t - c)`. -/
theorem ChainHom.mem_chainPiece {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (N : ℕ) {t u q : ℤ}
    {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.chainPiece N t u q) :
    Φ.toFun f ∈ M'.chainPiece N (t + b₀ + i₀) (u + p₀ - 2 * N * i₀) (q + 2 * i₀) := by
  rw [M.eq_sum_chainComp_of_mem_chainPiece N hf, map_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : q ≤ 2 * (c : ℤ)
  · refine M'.koszulChains_le_chainPiece N (c := (c : ℤ) + i₀) (p := u + 2 * (N : ℤ) * c + p₀)
      (b := t - c + b₀) (by ring) (by ring) (by omega)
      (Φ.mem _ _ _ _ (M.chainComp_mem_koszulChains _ _ _ f))
  · have h0 : M.chainComp (c : ℤ) (u + 2 * (N : ℤ) * (c : ℤ)) (t - (c : ℤ)) f = 0 := by
      funext I
      rw [M.chainComp_of_mem_chainPiece N rfl (by ring) hf]
      by_cases hI : (I.card : ℤ) = c
      · rw [if_pos hI]
        exact (hf I).2 (by omega)
      · rw [if_neg hI]
        rfl
    rw [h0, map_zero]
    exact zero_mem _

/-- G2-2. The map of bigraded filtered complexes induced by a homogeneous chain map that
commutes with the exterior multiplication by the `π_i` and with the signed differentials. -/
def ChainHom.toBFCHom {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (N : ℕ) (hM : M.IsBalanced N)
    (hM' : M'.IsBalanced N)
    (hminus : ∀ f, Φ.toFun (M.dMinus N f) = M'.dMinus N (Φ.toFun f))
    (hvert : ∀ f, Φ.toFun (M.vertSigned f) = M'.vertSigned (Φ.toFun f)) (t₀ u₀ q₀ : ℤ) :
    BFC.Hom (M.rasBFC N hM t₀ u₀ q₀)
      (M'.rasBFC N hM' (t₀ + b₀ + i₀) (u₀ + p₀ - 2 * N * i₀) (q₀ + 2 * i₀)) where
  f := HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm)
  comm := HomologyPlus.map_comp_differentialN Φ.toFun (isPlusMap_of_comm Φ.comm) hM hM'
    fun f => by
      rw [dTotal, dTotal, LinearMap.add_apply, LinearMap.add_apply, map_add, hminus, hvert]
  le i j p := by
    refine Submodule.map_le_iff_le_comap.mp ?_
    have h := HomologyPlus.map_filtrationN_le Φ.toFun (isPlusMap_of_comm Φ.comm) (N := N)
      (N' := N) (t := i + t₀) (u := j + u₀) (q := p + q₀)
      (fun f hf => Φ.mem_chainPiece N hf)
    have e1 : i + t₀ + b₀ + i₀ = i + (t₀ + b₀ + i₀) := by ring
    have e2 : j + u₀ + p₀ - 2 * (N : ℤ) * i₀ = j + (u₀ + p₀ - 2 * (N : ℤ) * i₀) := by ring
    have e3 : p + q₀ + 2 * i₀ = p + (q₀ + 2 * i₀) := by ring
    rw [e1, e2, e3] at h
    exact h

/-! ### The criterion by Hochschild homology -/

/-- G2-5. A homogeneous chain map that is bijective on Hochschild homology in every tridegree
and commutes up to a unit with the maps induced by the differentials of the complexes induces
isomorphisms on triply graded homology. -/
theorem ChainHom.isTripleIso_of_bijective {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (u : kˣ)
    (hΦ : ∀ f, Φ.toFun (M.vert f) = (u : k) • M'.vert (Φ.toFun f))
    (hbij : ∀ (i p b : ℤ) {i' p' b' : ℤ} (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b'),
      Function.Bijective (Φ.hom i p b hi hp hb)) : Φ.IsTripleIso := by
  -- a cycle whose image is a boundary is a boundary
  have hinj : ∀ (i p b : ℤ) (f : Finset (Fin n) → M.carrier), f ∈ M.hochschildCycles i p b →
      Φ.toFun f ∈ M'.hochschildBoundaries (i + i₀) (p + p₀) (b + b₀) →
      f ∈ M.hochschildBoundaries i p b := by
    intro i p b f hf hΦf
    have h0 : Φ.hom i p b rfl rfl rfl (hochschildHomology.mk M i p b ⟨f, hf⟩) = 0 := by
      rw [ChainHom.hom_mk, hochschildHomology.mk_eq_zero_iff]
      exact hΦf
    have h1 := (hbij i p b rfl rfl rfl).1 (h0.trans (map_zero _).symm)
    exact (hochschildHomology.mk_eq_zero_iff M i p b _).mp h1
  -- every cycle of the target is the image of a cycle up to a boundary
  have hsurj : ∀ (i p b : ℤ) (g : Finset (Fin n') → M'.carrier),
      g ∈ M'.hochschildCycles (i + i₀) (p + p₀) (b + b₀) →
      ∃ f ∈ M.hochschildCycles i p b,
        g - Φ.toFun f ∈ M'.hochschildBoundaries (i + i₀) (p + p₀) (b + b₀) := by
    intro i p b g hg
    obtain ⟨x, hx⟩ := (hbij i p b rfl rfl rfl).2 (hochschildHomology.mk M' _ _ _ ⟨g, hg⟩)
    obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M i p b x
    refine ⟨f, hf, ?_⟩
    rw [ChainHom.hom_mk, eq_comm, ← sub_eq_zero, ← map_sub,
      hochschildHomology.mk_eq_zero_iff] at hx
    exact hx
  have hu : ∀ f, M'.vert (Φ.toFun f) = ((u⁻¹ : kˣ) : k) • Φ.toFun (M.vert f) := by
    intro f
    rw [hΦ, smul_smul, Units.inv_mul, one_smul]
  refine ⟨fun i p b f hf hΦf => ?_, fun i p b g hg => ?_⟩
  · obtain ⟨hf1, -⟩ := Submodule.mem_inf.mp hf
    obtain ⟨β, hβ, _, ⟨g', hg', rfl⟩, hsum⟩ := Submodule.mem_sup.mp hΦf
    rw [show b + b₀ - 1 = b - 1 + b₀ by ring] at hg'
    obtain ⟨g, hg, hgg⟩ := hsurj i p (b - 1) g' hg'
    have hvg : M.vert g ∈ M.hochschildCycles i p b :=
      M.compLeft_d_mem_hochschildCycles (sub_add_cancel b 1) g hg
    have h1 : f - ((u⁻¹ : kˣ) : k) • M.vert g ∈ M.hochschildBoundaries i p b := by
      refine hinj i p b _ (sub_mem hf1 (Submodule.smul_mem _ _ hvg)) ?_
      have e : Φ.toFun (f - ((u⁻¹ : kˣ) : k) • M.vert g) = β + M'.vert (g' - Φ.toFun g) := by
        rw [map_sub, map_smul, ← hu, ← hsum, map_sub]
        abel
      rw [e]
      exact add_mem hβ (M'.compLeft_d_mem_hochschildBoundaries (by ring) hgg)
    refine Submodule.mem_sup.mpr ⟨_, h1, M.vert (((u⁻¹ : kˣ) : k) • g),
      ⟨_, Submodule.smul_mem _ _ hg, rfl⟩, ?_⟩
    rw [map_smul]
    abel
  · obtain ⟨hg1, hg2⟩ := Submodule.mem_inf.mp hg
    obtain ⟨f, hf, hgf⟩ := hsurj i p b g hg1
    refine ⟨f, Submodule.mem_inf.mpr ⟨hf, ?_⟩, Submodule.mem_sup_left hgf⟩
    refine hinj i p (b + 1) _ (M.compLeft_d_mem_hochschildCycles rfl f hf) ?_
    have e : Φ.toFun (M.vert f) = (u : k) • (M'.vert g - M'.vert (g - Φ.toFun f)) := by
      rw [hΦ, map_sub]
      abel_nf
    have hg2' : M'.vert g ∈ M'.hochschildBoundaries (i + i₀) (p + p₀) (b + 1 + b₀) := by
      rw [show b + 1 + b₀ = b + b₀ + 1 by ring]
      exact hg2
    change Φ.toFun (M.vert f) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _
      (sub_mem hg2' (M'.compLeft_d_mem_hochschildBoundaries (by ring) hgf))

/-! ### Representatives of the second page -/

section Representatives

variable (M : BimoduleComplex k n) (N : ℕ)

/-- The class of a Koszul cycle is killed by the map induced by the differential of the complex
exactly when the differential maps the cycle to a Koszul boundary. -/
theorem hochschildHomologyMap_mk_eq_zero_iff (c p b b' : ℤ) (hb : b + 1 = b')
    (x : ↥(M.hochschildCycles c p b)) :
    hochschildHomologyMap M c p b b' hb (hochschildHomology.mk M c p b x) = 0 ↔
      M.vert x ∈ M.hochschildBoundaries c p b' := by
  rw [hochschildHomologyMap_mk, hochschildHomology.mk_eq_zero_iff]
  rfl

/-- The class of a Koszul cycle lies in the image of the map induced by the differential of the
complex exactly when the cycle represents the zero class of the triply graded homology. -/
theorem mk_mem_range_hochschildHomologyMap_iff (c p b : ℤ) (x : ↥(M.hochschildCycles c p b)) :
    hochschildHomology.mk M c p b x ∈
        LinearMap.range (hochschildHomologyMap M c p (b - 1) b (sub_add_cancel b 1)) ↔
      (x : Finset (Fin n) → M.carrier) ∈ M.tripleBoundaries c p b := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := hochschildHomology.mk_surjective M c p (b - 1) y
    rw [hochschildHomologyMap_mk, eq_comm, ← sub_eq_zero, ← map_sub,
      hochschildHomology.mk_eq_zero_iff] at hy
    refine Submodule.mem_sup.mpr ⟨_, hy, M.vert y, ⟨y, y.2, rfl⟩, ?_⟩
    change (x : Finset (Fin n) → M.carrier) - M.vert y + M.vert y = x
    abel
  · intro h
    obtain ⟨β, hβ, _, ⟨y, hy, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    refine ⟨hochschildHomology.mk M c p (b - 1) ⟨y, hy⟩, ?_⟩
    rw [hochschildHomologyMap_mk, eq_comm, ← sub_eq_zero, ← map_sub,
      hochschildHomology.mk_eq_zero_iff]
    change (x : Finset (Fin n) → M.carrier) - M.vert y ∈ _
    rw [← hsum, add_sub_cancel_right]
    exact hβ

/-- A representative of a class of the triply graded homology of Hochschild degree `c` gives an
element of `Z_2` at the filtration degree `2 c`, for any shift `s` of the index of the
filtration. -/
theorem ofHomogeneous_mk_mem_cycles_two (hM : M.IsBalanced N) {c p b u tB tC s q : ℤ}
    (hp : p = u + 2 * (N : ℤ) * c) (hB : b + c = tB) (hC : b + 1 + c = tC) (hq : q + s = 2 * c)
    (x : ↥(M.hochschildCycles c p b))
    (hx : (x : Finset (Fin n) → M.carrier) ∈ M.tripleCycles c p b) :
    HomologyPlus.ofHomogeneous M c p b (hochschildHomology.mk M c p b x) ∈
      FilteredComplex.cycles (M.differentialN N hM) (fun y => M.filtrationN N tB u (y + s))
        (fun y => M.filtrationN N tC u (y + s)) 2 q := by
  refine FilteredComplex.mem_cycles_two_of_split (M.differentialN N hM) M.differentialVert
    (M.differentialMinus N hM) (M.differentialN_eq N hM) _ _ q
    (LinearMap.range (HomologyPlus.ofHomogeneous M c p b)) ?_ ?_ ⟨_, rfl⟩ ?_
  · exact M.range_ofHomogeneous_le_filtrationN N hp hB (by omega)
  · rintro _ ⟨y, rfl⟩
    exact M.differentialMinus_ofHomogeneous_mem N hM hp hB (by omega) (by omega) y
  · rw [M.differentialVert_ofHomogeneous c p b (b + 1) rfl,
      (M.hochschildHomologyMap_mk_eq_zero_iff c p b (b + 1) rfl x).mpr
        (Submodule.mem_inf.mp hx).2, map_zero, smul_zero]

/-- Every element of `Z_2` at the filtration degree `2 c` is, modulo the denominator of `E_2`,
the class of a representative of a class of the triply graded homology of Hochschild degree
`c`. -/
theorem exists_sub_ofHomogeneous_mk_mem_boundaries_two (hM : M.IsBalanced N)
    {c p b u tB tC s q : ℤ} (tA : ℤ) (hp : p = u + 2 * (N : ℤ) * c) (hB : b + c = tB)
    (hC : b + 1 + c = tC) (hq : q + s = 2 * c) {z : M.HomologyPlus}
    (hz : z ∈ FilteredComplex.cycles (M.differentialN N hM)
      (fun y => M.filtrationN N tB u (y + s)) (fun y => M.filtrationN N tC u (y + s)) 2 q) :
    ∃ x : ↥(M.hochschildCycles c p b),
      (x : Finset (Fin n) → M.carrier) ∈ M.tripleCycles c p b ∧
        z - HomologyPlus.ofHomogeneous M c p b (hochschildHomology.mk M c p b x) ∈
          FilteredComplex.boundaries (M.differentialN N hM) (M.differentialN N hM)
            (fun y => M.filtrationN N tA u (y + s)) (fun y => M.filtrationN N tB u (y + s))
            (fun y => M.filtrationN N tC u (y + s)) 2 q := by
  have hBC : tB + 1 = tC := by omega
  have hBsup : M.filtrationN N tB u (q + s) ≤
      LinearMap.range (HomologyPlus.ofHomogeneous M c p b) ⊔ M.filtrationN N tB u (q + 1 + s) :=
    M.filtrationN_le_sup N hp hB (by omega) (by omega)
  have hCdisj : Disjoint (LinearMap.range (HomologyPlus.ofHomogeneous M c p (b + 1)))
      (M.filtrationN N tC u (q + 2 + s)) :=
    M.disjoint_range_ofHomogeneous_filtrationN N hp hC (by omega)
  have hDB : M.filtrationN N tB u (q + 1 + s) ≤
      (M.filtrationN N tC u (q + 2 + s)).comap (M.differentialN N hM) := by
    have h := M.differentialN_filtrationN_le N hM tB u (2 * c + 1)
    rwa [hBC, M.filtrationN_odd N tC u c, show 2 * c + 1 = q + 1 + s by omega,
      show 2 * c + 2 = q + 2 + s by omega] at h
  have h₀B : LinearMap.range (HomologyPlus.ofHomogeneous M c p b) ≤
      (LinearMap.range (HomologyPlus.ofHomogeneous M c p (b + 1))).comap M.differentialVert := by
    rintro _ ⟨y, rfl⟩
    change M.differentialVert (HomologyPlus.ofHomogeneous M c p b y) ∈
      LinearMap.range (HomologyPlus.ofHomogeneous M c p (b + 1))
    rw [M.differentialVert_ofHomogeneous c p b (b + 1) rfl y]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩
  have h₁B : LinearMap.range (HomologyPlus.ofHomogeneous M c p b) ≤
      (M.filtrationN N tC u (q + 2 + s)).comap (M.differentialMinus N hM) := by
    rintro _ ⟨y, rfl⟩
    exact M.differentialMinus_ofHomogeneous_mem N hM hp hB hBC (by omega) y
  obtain ⟨_, ⟨x, rfl⟩, hs0, hsub⟩ :=
    FilteredComplex.exists_sub_mem_boundaries_two_of_split (M.differentialN N hM)
      M.differentialVert (M.differentialMinus N hM) (M.differentialN_eq N hM)
      (fun y => M.filtrationN N tA u (y + s)) (fun y => M.filtrationN N tB u (y + s))
      (fun y => M.filtrationN N tC u (y + s)) q _ _ hBsup hCdisj hDB h₀B h₁B hz
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective M c p b x
  refine ⟨x, Submodule.mem_inf.mpr ⟨x.2, ?_⟩, hsub⟩
  rw [M.differentialVert_ofHomogeneous c p b (b + 1) rfl] at hs0
  have h1 := eq_zero_of_neg_one_pow_smul_eq_zero _ hs0
  have h2 := HomologyPlus.ofHomogeneous_injective M c p (b + 1) (h1.trans (map_zero _).symm)
  exact (M.hochschildHomologyMap_mk_eq_zero_iff c p b (b + 1) rfl x).mp h2

/-- The class of a Koszul cycle of Hochschild degree `c` lies in the denominator of `E_2` at
the filtration degree `2 c` exactly when the cycle represents the zero class of the triply
graded homology. -/
theorem ofHomogeneous_mk_mem_boundaries_two_iff (hM : M.IsBalanced N)
    {c p b u tA tB tC s q : ℤ} (hp : p = u + 2 * (N : ℤ) * c) (hA : b - 1 + c = tA)
    (hB : b + c = tB) (hC : b + 1 + c = tC) (hq : q + s = 2 * c)
    (x : ↥(M.hochschildCycles c p b)) :
    HomologyPlus.ofHomogeneous M c p b (hochschildHomology.mk M c p b x) ∈
        FilteredComplex.boundaries (M.differentialN N hM) (M.differentialN N hM)
          (fun y => M.filtrationN N tA u (y + s)) (fun y => M.filtrationN N tB u (y + s))
          (fun y => M.filtrationN N tC u (y + s)) 2 q ↔
      (x : Finset (Fin n) → M.carrier) ∈ M.tripleBoundaries c p b := by
  have hAB : tA + 1 = tB := by omega
  have hBC : tB + 1 = tC := by omega
  have hAsup : M.filtrationN N tA u (q - 1 + s) ≤
      LinearMap.range (HomologyPlus.ofHomogeneous M c p (b - 1)) ⊔
        M.filtrationN N tA u (q + 1 + s) :=
    M.filtrationN_le_sup N hp hA (by omega) (by omega)
  have hSA : LinearMap.range (HomologyPlus.ofHomogeneous M c p (b - 1)) ≤
      M.filtrationN N tA u (q - 1 + s) :=
    M.range_ofHomogeneous_le_filtrationN N hp hA (by omega)
  have hBdisj : Disjoint (LinearMap.range (HomologyPlus.ofHomogeneous M c p b))
      (M.filtrationN N tB u (q + 1 + s)) :=
    M.disjoint_range_ofHomogeneous_filtrationN N hp hB (by omega)
  have hB' : M.filtrationN N tB u (q + 1 + s) ≤ M.filtrationN N tB u (q + s) :=
    M.filtrationN_le N tB u (by omega)
  have hSB : LinearMap.range (HomologyPlus.ofHomogeneous M c p b) ≤
      M.filtrationN N tB u (q + s) :=
    M.range_ofHomogeneous_le_filtrationN N hp hB (by omega)
  have hDB : M.filtrationN N tB u (q + 1 + s) ≤
      (M.filtrationN N tC u (q + 2 + s)).comap (M.differentialN N hM) := by
    have h := M.differentialN_filtrationN_le N hM tB u (2 * c + 1)
    rwa [hBC, M.filtrationN_odd N tC u c, show 2 * c + 1 = q + 1 + s by omega,
      show 2 * c + 2 = q + 2 + s by omega] at h
  have hDA : M.filtrationN N tA u (q + 1 + s) ≤
      (M.filtrationN N tB u (q + 1 + s)).comap (M.differentialN N hM) := by
    have h := M.differentialN_filtrationN_le N hM tA u (q + 1 + s)
    rwa [hAB] at h
  have h₀A : LinearMap.range (HomologyPlus.ofHomogeneous M c p (b - 1)) ≤
      (LinearMap.range (HomologyPlus.ofHomogeneous M c p b)).comap M.differentialVert := by
    rintro _ ⟨y, rfl⟩
    change M.differentialVert (HomologyPlus.ofHomogeneous M c p (b - 1) y) ∈
      LinearMap.range (HomologyPlus.ofHomogeneous M c p b)
    rw [M.differentialVert_ofHomogeneous c p (b - 1) b (sub_add_cancel b 1) y]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩
  have h₁A : LinearMap.range (HomologyPlus.ofHomogeneous M c p (b - 1)) ≤
      (M.filtrationN N tB u (q + 1 + s)).comap (M.differentialMinus N hM) := by
    rintro _ ⟨y, rfl⟩
    exact M.differentialMinus_ofHomogeneous_mem N hM hp hA hAB (by omega) y
  rw [FilteredComplex.mem_boundaries_two_iff_of_split (M.differentialN N hM) M.differentialVert
    (M.differentialMinus N hM) (M.differentialN_eq N hM)
    (fun y => M.filtrationN N tA u (y + s)) (fun y => M.filtrationN N tB u (y + s))
    (fun y => M.filtrationN N tC u (y + s)) q _ _ _ hAsup hSA hBdisj hB' hSB hDB hDA h₀A h₁A
    ⟨_, rfl⟩, ← M.mk_mem_range_hochschildHomologyMap_iff c p b x]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    rw [M.differentialVert_ofHomogeneous c p (b - 1) b (sub_add_cancel b 1), ← map_zsmul,
      ← map_zsmul] at hy
    exact ⟨_, HomologyPlus.ofHomogeneous_injective M c p b hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨HomologyPlus.ofHomogeneous M c p (b - 1) (((-1 : ℤ) ^ c.natAbs) • y), ⟨_, rfl⟩, ?_⟩
    rw [M.differentialVert_ofHomogeneous c p (b - 1) b (sub_add_cancel b 1), map_zsmul, hy,
      map_zsmul, smul_smul, ← mul_pow]
    simp

end Representatives

/-! ### The page-two criterion -/

/-- A homogeneous chain map that induces isomorphisms on triply graded homology induces a
bijection between the terms `E_2` of the spectral sequences of the deformed Koszul complexes,
for any shifts of the indices of the filtrations that match the degrees of the map. -/
theorem ChainHom.pageMap_two_bijective {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (N : ℕ) (hM : M.IsBalanced N)
    (hM' : M'.IsBalanced N) (hiso : Φ.IsTripleIso) {tA tB tC u s tA' tB' tC' u' s' : ℤ}
    (hAB : tA + 1 = tB) (hBC : tB + 1 = tC) (hA' : tA + b₀ + i₀ = tA')
    (hB' : tB + b₀ + i₀ = tB') (hC' : tC + b₀ + i₀ = tC')
    (hu' : u + p₀ - 2 * (N : ℤ) * i₀ = u') (hs' : s + 2 * i₀ = s')
    (hcomm : HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm) ∘ₗ M.differentialN N hM =
      M'.differentialN N hM' ∘ₗ HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm))
    (hfA : ∀ q, M.filtrationN N tA u (q + s) ≤
      (M'.filtrationN N tA' u' (q + s')).comap
        (HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm)))
    (hfB : ∀ q, M.filtrationN N tB u (q + s) ≤
      (M'.filtrationN N tB' u' (q + s')).comap
        (HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm)))
    (hfC : ∀ q, M.filtrationN N tC u (q + s) ≤
      (M'.filtrationN N tC' u' (q + s')).comap
        (HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm)))
    (q : ℤ) :
    Function.Bijective
      (FilteredComplex.pageMap (M.differentialN N hM) (M.differentialN N hM)
        (M'.differentialN N hM') (M'.differentialN N hM')
        (fun y => M.filtrationN N tA u (y + s)) (fun y => M.filtrationN N tB u (y + s))
        (fun y => M.filtrationN N tC u (y + s)) (fun y => M'.filtrationN N tA' u' (y + s'))
        (fun y => M'.filtrationN N tB' u' (y + s')) (fun y => M'.filtrationN N tC' u' (y + s'))
        (HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm))
        (HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm))
        (HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm)) hcomm hcomm hfA hfB hfC 2 q) := by
  rcases Int.even_or_odd' (q + s) with ⟨c, hc | hc⟩
  · -- the even filtration degrees: the classes of Hochschild degree `c`
    have hp : u + 2 * (N : ℤ) * c = u + 2 * (N : ℤ) * c := rfl
    have hp' : u + 2 * (N : ℤ) * c + p₀ = u' + 2 * (N : ℤ) * (c + i₀) := by
      rw [← hu']
      ring
    have hA : tB - c - 1 + c = tA := by omega
    have hB : tB - c + c = tB := by ring
    have hC : tB - c + 1 + c = tC := by omega
    have hA1 : tB - c + b₀ - 1 + (c + i₀) = tA' := by omega
    have hB1 : tB - c + b₀ + (c + i₀) = tB' := by omega
    have hC1 : tB - c + b₀ + 1 + (c + i₀) = tC' := by omega
    have hq' : q + s' = 2 * (c + i₀) := by omega
    have key : ∀ x : ↥(M.hochschildCycles c (u + 2 * (N : ℤ) * c) (tB - c)),
        HomologyPlus.map Φ.toFun (isPlusMap_of_comm Φ.comm)
            (HomologyPlus.ofHomogeneous M c _ _ (hochschildHomology.mk M c _ _ x)) =
          HomologyPlus.ofHomogeneous M' (c + i₀) _ _ (hochschildHomology.mk M' (c + i₀)
            (u + 2 * (N : ℤ) * c + p₀) (tB - c + b₀)
            ⟨Φ.toFun x, Φ.mem_cycles rfl rfl rfl x.2⟩) := fun x => rfl
    refine ⟨?_, ?_⟩
    · rw [FilteredComplex.pageMap_injective_iff]
      intro y hy hΦy
      obtain ⟨x, hx, hsub⟩ := M.exists_sub_ofHomogeneous_mk_mem_boundaries_two N hM tA hp hB hC
        hc hy
      have h1 := FilteredComplex.map_mem_boundaries hcomm hcomm hfA hfB hfC hsub
      rw [map_sub] at h1
      have h2 := (Submodule.sub_mem_iff_right _ hΦy).mp h1
      rw [key] at h2
      have h3 := (M'.ofHomogeneous_mk_mem_boundaries_two_iff N hM' hp' hA1 hB1 hC1 hq' _).mp h2
      have h4 := hiso.inj c _ _ x hx h3
      have h5 := (M.ofHomogeneous_mk_mem_boundaries_two_iff N hM hp hA hB hC hc x).mpr h4
      exact (Submodule.sub_mem_iff_left _ h5).mp hsub
    · rw [FilteredComplex.pageMap_surjective_iff]
      intro y' hy'
      obtain ⟨x', hx', hsub'⟩ := M'.exists_sub_ofHomogeneous_mk_mem_boundaries_two N hM' tA'
        hp' hB1 hC1 hq' hy'
      obtain ⟨f, hf, hgf⟩ := hiso.surj c _ _ x' hx'
      have hfc := (Submodule.mem_inf.mp hf).1
      refine ⟨HomologyPlus.ofHomogeneous M c _ _ (hochschildHomology.mk M c _ _ ⟨f, hfc⟩),
        M.ofHomogeneous_mk_mem_cycles_two N hM hp hB hC hc ⟨f, hfc⟩ hf, ?_⟩
      rw [key]
      have h1 := (M'.ofHomogeneous_mk_mem_boundaries_two_iff N hM' hp' hA1 hB1 hC1 hq'
        (x' - ⟨Φ.toFun f, Φ.mem_cycles rfl rfl rfl hfc⟩)).mpr hgf
      rw [map_sub, map_sub] at h1
      have h2 := add_mem hsub' h1
      rwa [sub_add_sub_cancel] at h2
  · -- the odd filtration degrees: both terms vanish
    have h1 := FilteredComplex.subsingleton_page_of_eq_succ (M.differentialN N hM)
      (M.differentialN N hM) (fun y => M.filtrationN N tA u (y + s))
      (fun y => M.filtrationN N tB u (y + s)) (fun y => M.filtrationN N tC u (y + s)) 2 q (by
        change M.filtrationN N tB u (q + s) = M.filtrationN N tB u (q + 1 + s)
        rw [show q + s = 2 * c + 1 by omega, show q + 1 + s = 2 * c + 2 by omega]
        exact M.filtrationN_odd N _ _ c)
    have h2 := FilteredComplex.subsingleton_page_of_eq_succ (M'.differentialN N hM')
      (M'.differentialN N hM') (fun y => M'.filtrationN N tA' u' (y + s'))
      (fun y => M'.filtrationN N tB' u' (y + s')) (fun y => M'.filtrationN N tC' u' (y + s')) 2 q
      (by
        change M'.filtrationN N tB' u' (q + s') = M'.filtrationN N tB' u' (q + 1 + s')
        rw [show q + s' = 2 * (c + i₀) + 1 by omega,
          show q + 1 + s' = 2 * (c + i₀) + 2 by omega]
        exact M'.filtrationN_odd N _ _ (c + i₀))
    exact ⟨fun a b _ => h1.elim a b, fun y => ⟨0, h2.elim _ _⟩⟩

/-- G2-3. **The page-two criterion.** A homogeneous chain map that commutes with the exterior
multiplication by the `π_i` and with the signed differentials and induces isomorphisms on triply
graded homology induces an isomorphism on the second page. -/
theorem ChainHom.isPageIso_two_toBFCHom {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (N : ℕ) (hM : M.IsBalanced N)
    (hM' : M'.IsBalanced N)
    (hminus : ∀ f, Φ.toFun (M.dMinus N f) = M'.dMinus N (Φ.toFun f))
    (hvert : ∀ f, Φ.toFun (M.vertSigned f) = M'.vertSigned (Φ.toFun f))
    (hiso : Φ.IsTripleIso) (t₀ u₀ q₀ : ℤ) :
    (Φ.toBFCHom N hM hM' hminus hvert t₀ u₀ q₀).IsPageIso 2 := by
  intro i j p
  rw [BFC.Hom.pageMap_eq]
  exact Φ.pageMap_two_bijective N hM hM' hiso (tA := i - 1 + t₀) (tB := i + t₀)
    (tC := i + 1 + t₀) (u := j + u₀) (s := q₀) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) _ _ _ _ p

/-- G2-4 = the form in which D2 and D3 use the criterion. -/
theorem ChainHom.e2Equiv_rasBFC {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (N : ℕ) (hM : M.IsBalanced N)
    (hM' : M'.IsBalanced N)
    (hminus : ∀ f, Φ.toFun (M.dMinus N f) = M'.dMinus N (Φ.toFun f))
    (hvert : ∀ f, Φ.toFun (M.vertSigned f) = M'.vertSigned (Φ.toFun f))
    (hiso : Φ.IsTripleIso) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv (M.rasBFC N hM t₀ u₀ q₀)
      (M'.rasBFC N hM' (t₀ + b₀ + i₀) (u₀ + p₀ - 2 * N * i₀) (q₀ + 2 * i₀)) :=
  BFC.E2Equiv.hom (Φ.toBFCHom N hM hM' hminus hvert t₀ u₀ q₀) (M.isComplex_rasBFC N hM _ _ _)
    (M'.isComplex_rasBFC N hM' _ _ _) (Φ.isPageIso_two_toBFCHom N hM hM' hminus hvert hiso t₀ u₀ q₀)

end BimoduleComplex

end Soergel
