import Canon.NumberTheory.ArithmeticDuality.PoitouTate
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Topology.Algebra.ContinuousMonoidHom

universe u

open scoped NumberField

/-- The central embedding problem: a central extension `1 → M → E → G → 1` of finite groups
(`M` central in `E`) together with a continuous surjection `φ : Γ ↠ G`, `Γ` a topological group
(`G_S`), so that an open kernel is continuity into the discrete `G`.
See more: milne-adt, §9, p.125 (pdf p.133), prose, 'The central embedding problem'.
Catalogue: nt-def-embedding-problem. -/
structure EmbeddingProblem (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (M E G : Type*) [CommGroup M] [Group E] [Finite E] [Group G] where
  /-- The extension `1 → M → E → G → 1`. -/
  extension : GroupExtension M E G
  /-- `M` is central in `E`. -/
  inl_mem_center : ∀ m : M, extension.inl m ∈ Subgroup.center E
  /-- The surjection `φ : Γ ↠ G`. -/
  proj : Γ →* G
  /-- `φ` is continuous for the discrete topology on `G`: its kernel is open. -/
  isOpen_ker_proj : IsOpen (proj.ker : Set Γ)
  /-- `φ` is surjective. -/
  proj_surjective : Function.Surjective proj

namespace EmbeddingProblem

variable {Γ M E G : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommGroup M]
  [Group E] [Finite E] [Group G] (P : EmbeddingProblem Γ M E G)

/-- `Φ : Γ → E` solves the embedding problem: `Φ` is continuous (open kernel), surjective, and
lifts `φ`, i.e. `π ∘ Φ = φ` for the projection `π : E → G` of the extension.
See more: milne-adt, §9, p.125 (pdf p.133), prose, 'The central embedding problem'.
Catalogue: nt-def-embedding-problem. -/
def IsSolution (Φ : Γ →* E) : Prop :=
  IsOpen (Φ.ker : Set Γ) ∧ Function.Surjective Φ ∧ P.extension.rightHom.comp Φ = P.proj

/-- The embedding problem has a solution: some continuous surjection `Φ : Γ ↠ E` lifts `φ`.
See more: milne-adt, §9, p.125 (pdf p.133), prose, 'The central embedding problem'.
Catalogue: nt-def-embedding-problem. -/
def IsSolvable : Prop :=
  ∃ Φ : Γ →* E, P.IsSolution Φ

variable {Gv : Type*} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv] (ι : Gv →ₜ* Γ)

/-- `G_v ≤ G`, the image of the local group `G_v` under `φ ∘ ι`.
See more: milne-adt, §9, p.125 (pdf p.133), prose, following the definition of the embedding problem.
Catalogue: nt-def-local-embedding-problem. -/
def decompositionImage : Subgroup G :=
  (P.proj.comp ι.toMonoidHom).range

/-- `E_v ≤ E`, the inverse image of `G_v` under the projection `π : E → G`.
See more: milne-adt, §9, p.125 (pdf p.133), prose, following the definition of the embedding problem.
Catalogue: nt-def-local-embedding-problem. -/
def decompositionPreimage : Subgroup E :=
  (P.decompositionImage ι).comap P.extension.rightHom

/-- The local embedding problem at `v`: the central extension `1 → M → E_v → G_v → 1` restricted
from `E`, with the surjection `G_v ↠ G_v` (local group onto its image) induced by `φ ∘ ι`.
See more: milne-adt, §9, p.125 (pdf p.133), prose, following the definition of the embedding problem.
Catalogue: nt-def-local-embedding-problem. -/
def localize : EmbeddingProblem Gv M (P.decompositionPreimage ι) (P.decompositionImage ι) where
  extension :=
    { inl := P.extension.inl.codRestrict _ fun m => by
        change P.extension.rightHom (P.extension.inl m) ∈ P.decompositionImage ι
        rw [GroupExtension.rightHom_inl]
        exact Subgroup.one_mem _
      rightHom := (P.extension.rightHom.comp (P.decompositionPreimage ι).subtype).codRestrict _
        fun x => x.2
      inl_injective := fun a b h => P.extension.inl_injective (congrArg Subtype.val h)
      range_inl_eq_ker_rightHom := by
        ext ⟨x, hx⟩
        have h := SetLike.ext_iff.mp P.extension.range_inl_eq_ker_rightHom x
        rw [MonoidHom.mem_range, MonoidHom.mem_ker] at h ⊢
        refine ⟨fun ⟨m, hm⟩ => Subtype.ext (h.mp ⟨m, congrArg Subtype.val hm⟩), fun h1 => ?_⟩
        obtain ⟨m, hm⟩ := h.mpr (congrArg Subtype.val h1)
        exact ⟨m, Subtype.ext hm⟩
      rightHom_surjective := by
        rintro ⟨g, hg⟩
        obtain ⟨e, he⟩ := P.extension.rightHom_surjective g
        exact ⟨⟨e, show P.extension.rightHom e ∈ _ from he ▸ hg⟩, Subtype.ext he⟩ }
  inl_mem_center m := Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (P.inl_mem_center m) y)
  proj := (P.proj.comp ι.toMonoidHom).codRestrict (P.decompositionImage ι) fun x => ⟨x, rfl⟩
  isOpen_ker_proj := by
    convert P.isOpen_ker_proj.preimage ι.continuous using 1
    ext x
    simp [MonoidHom.mem_ker]
  proj_surjective := by
    rintro ⟨g, x, rfl⟩
    exact ⟨x, rfl⟩

/-- The local embedding problem at `v` has a solution: a continuous homomorphism from the local
group to `E_v` (open kernel, `G_v` a topological group) lifting `G_v ↠ G_v` (not necessarily
surjective; see the module doc).
See more: milne-adt, §9, p.125 (pdf p.133), prose, following the definition of the embedding problem.
Catalogue: nt-def-local-embedding-problem. -/
def IsLocallySolvable : Prop :=
  ∃ Ψ : Gv →* P.decompositionPreimage ι,
    IsOpen (Ψ.ker : Set Gv) ∧ (P.localize ι).extension.rightHom.comp Ψ = (P.localize ι).proj

end EmbeddingProblem

namespace NumberField

/-- The central embedding problem over `G_S = Gal(K_S/K)`, `K` a number field and `S` a set of
finite primes (with `S_∞`), for a central extension `1 → M → E → G → 1` of finite groups
(`G_S` is a topological group for its Krull topology; the instance is found by resolution).
See more: milne-adt, §9, p.125 (pdf p.133), prose, 'The central embedding problem'.
Catalogue: nt-def-embedding-problem. -/
abbrev EmbeddingProblemRamifiedIn (K : Type u) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (M E G : Type*) [CommGroup M] [Group E]
    [Finite E] [Group G] :=
  EmbeddingProblem (GaloisGroupRamifiedIn K S) M E G

end NumberField
