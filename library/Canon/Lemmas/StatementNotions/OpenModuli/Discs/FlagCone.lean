/-
Cones over surfaces with flags of filling systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cones
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Least
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.FillingCover

/-!
# Cones over flags of filling systems

On a simply connected surface every chain of filling systems can be extended by the least filling
system. So the chains of the moduli of such surfaces contract.

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily.cone`: the flag with the least filling system in front.
* `StatementNotions.OpenModuli.discPart`: the simply connected surfaces.
* `StatementNotions.OpenModuli.flagCone`: the cones over them.
-/

open CategoryTheory Simplicial ChainFactorization Set
open scoped Manifold Prod

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L : Type u} {T : OrientationTheory L}

namespace FlaggedFamily

variable {α β : OpenClosedBoundary L} {k m n : ℕ}

/-- Families with the same flags are equal. -/
theorem ext_flag {P : Type} [Preorder P] {x y : FlaggedFamily T α β n P} (h : x.surface = y.surface)
    (ho : h ▸ x.orientation = y.orientation) (hf : ∀ k, h ▸ x.flag k = y.flag k) : x = y := by
  obtain ⟨X, o, f, _, _⟩ := x
  obtain ⟨Y, o', f', _, _⟩ := y
  obtain rfl : X = Y := h
  obtain rfl : o = o' := ho
  obtain rfl : f = f' := funext hf
  rfl

open Classical in
/-- The least filling system of a simply connected surface. -/
def base (x : FlaggedFamily T α β n (Fin (k + 1))) :
    Set (ArcClass ((𝓡∂ 2).boundary x.surface.carrier)) :=
  if SimplyConnectedSpace x.surface.carrier then x.surface.leastArcs else x.flag 0

theorem isFilling_base (x : FlaggedFamily T α β n (Fin (k + 1))) : x.surface.IsFilling x.base := by
  unfold base
  split_ifs
  · exact SurfaceFamily.isFilling_leastArcs
  · exact x.isFilling_flag 0

theorem base_subset (x : FlaggedFamily T α β n (Fin (k + 1))) (i : Fin (k + 1)) :
    x.base ⊆ x.flag i := by
  unfold base
  split_ifs
  · exact (x.isFilling_flag i).leastArcs_subset
  · exact x.monotone_flag (Fin.zero_le i)

/-- The flag with the least filling system in front. -/
def cone (x : FlaggedFamily T α β n (Fin (k + 1))) : FlaggedFamily T α β n (Fin (k + 1 + 1)) where
  surface := x.surface
  orientation := x.orientation
  flag := Fin.cons x.base x.flag
  isFilling_flag := Fin.cases x.isFilling_base x.isFilling_flag
  monotone_flag := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact x.base_subset j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => exact x.monotone_flag (Fin.succ_le_succ_iff.1 hij)

theorem IsIso.image_base {x y : FlaggedFamily T α β n (Fin (k + 1))} {φ} (h : IsIso x y φ) :
    y.base = h.1.isEmbeddingFamily.arcs '' x.base := by
  obtain ⟨h, ho, hf⟩ := h
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let e := ((h.isEmbeddingFamily.isOpenEmbedding b).isEmbedding.toHomeomorphOfSurjective
    (h.surjective b)).toHomotopyEquiv
  have he : SimplyConnectedSpace x.surface.carrier ↔ SimplyConnectedSpace y.surface.carrier :=
    ⟨fun _ => e.symm.simplyConnectedSpace, fun _ => e.simplyConnectedSpace⟩
  unfold base
  split_ifs with h₁ h₂ h₂
  · refine (SurfaceFamily.image_leastArcs h.isEmbeddingFamily h.surjective
      Function.surjective_id fun k b z => ?_).symm
    rcases k with k | k
    · exact (h.incoming k b z).symm
    · exact (h.outgoing k b z).symm
  · exact absurd (he.2 h₁) h₂
  · exact absurd (he.1 h₂) h₁
  · exact hf 0

theorem IsIso.cone {x y : FlaggedFamily T α β n (Fin (k + 1))} {φ} (h : IsIso x y φ) :
    IsIso x.cone y.cone φ :=
  ⟨h.1, h.2.1, Fin.cases h.image_base h.2.2⟩

/-- A monotone map with a new least element on both sides. -/
def consHom (η : Fin (m + 1) →o Fin (k + 1)) : Fin (m + 1 + 1) →o Fin (k + 1 + 1) where
  toFun := Fin.cons 0 (Fin.succ ∘ η)
  monotone' := by
    intro i j hij
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => exact Fin.succ_le_succ_iff.2 (η.monotone (Fin.succ_le_succ_iff.1 hij))

theorem cone_pull {l : ℕ} (x : FlaggedFamily T α β n (Fin (k + 1)))
    [h : SimplyConnectedSpace x.surface.carrier] (θ : Fin (l + 1) → Fin (n + 1))
    (η : Fin (m + 1) →o Fin (k + 1)) : x.cone.pull θ (consHom η) = (x.pull θ η).cone := by
  refine ext_flag rfl rfl (Fin.cases ?_ fun i => rfl)
  have h₁ : x.base = x.surface.leastArcs := if_pos h
  have h₂ : (x.pull θ η).base = (x.surface.comap θ).leastArcs := if_pos h
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact (SurfaceFamily.leastArcs_comap θ).symm

/-- Changing the base of a family does not change the cones. -/
theorem cone_pull_id {l : ℕ} (x : FlaggedFamily T α β n (Fin (k + 1)))
    (θ : Fin (l + 1) → Fin (n + 1)) : x.cone.pull θ .id = (x.pull θ .id).cone := by
  refine ext_flag rfl rfl (Fin.cases ?_ fun i => ?_)
  · by_cases h : SimplyConnectedSpace x.surface.carrier
    · have h₁ : x.base = x.surface.leastArcs := if_pos h
      have h₂ : (x.pull θ .id).base = (x.surface.comap θ).leastArcs := if_pos h
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      exact (SurfaceFamily.leastArcs_comap θ).symm
    · have h₁ : x.base = x.flag 0 := if_neg h
      have h₂ : (x.pull θ .id).base = x.flag 0 := if_neg h
      exact h₁.trans h₂.symm
  · have h₁ : (x.cone.pull θ .id).flag i.succ = x.flag i := rfl
    have h₂ : (x.pull θ .id).cone.flag i.succ = x.flag i := rfl
    exact h₁.trans h₂.symm

theorem pull_cone_zero (x : FlaggedFamily T α β n (Fin (k + 1))) (θ : Fin (m + 1) → Fin (n + 1))
    (η : Fin (k + 1) →o Fin (k + 1 + 1)) (hη : ∀ i, η i = Fin.succ i) :
    x.cone.pull θ η = x.pull θ .id :=
  ext_flag rfl rfl fun i => by
    show (Fin.cons x.base x.flag : Fin (k + 1 + 1) → _) (η i) = x.flag i
    rw [hη]
    rfl

end FlaggedFamily

variable {α β : OpenBoundary L} {n : ℕ}

theorem joined_cone {x y : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))}
    (h : (flagSystem T).joined α β (simplexPreord.obj ⦋n⦌) x y) :
    (flagSystem T).joined α β (simplexPreord.obj ⦋n + 1⦌) x.cone y.cone := by
  refine GluingSystem.joined_map (S := flagSystem T) (d := simplexPreord.obj ⦋n⦌)
    (d' := simplexPreord.obj ⦋n + 1⦌) (f := FlaggedFamily.cone) (fun x y ⟨h, ⟨φ, h₁⟩, ψ, h₀⟩ =>
      ⟨FlaggedFamily.cone (k := n) (n := 1) h, ?_, ?_⟩) h
  · exact (congrArg (fun z => ∃ φ, FlaggedFamily.IsIso (FlaggedFamily.cone x) z φ)
      (FlaggedFamily.cone_pull_id h (SimplexCategory.δ 1).toOrderHom)).mpr ⟨φ, h₁.cone⟩
  · exact (congrArg (fun z => ∃ φ, FlaggedFamily.IsIso (FlaggedFamily.cone y) z φ)
      (FlaggedFamily.cone_pull_id h (SimplexCategory.δ 0).toOrderHom)).mpr ⟨ψ, h₀.cone⟩

/-- The cone over the class of a surface with a flag. -/
def coneClass (n : ℕ) (σ : ((fillingFlags T).hom α β).simplices _⦋n⦌) :
    ((fillingFlags T).hom α β).simplices _⦋n + 1⦌ :=
  flagClass (FlaggedFamily.cone (flagClass_surjective σ).choose)

theorem coneClass_flagClass (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))) :
    coneClass n (flagClass x) = flagClass x.cone :=
  flagClass_eq.2 (joined_cone (flagClass_eq.1 (flagClass_surjective (flagClass x)).choose_spec))

theorem flagClass_eq_of_isIso {x y : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))} {φ}
    (h : FlaggedFamily.IsIso x y φ) : flagClass x = flagClass y :=
  flagClass_eq.2 (GluingSystem.joined_of_iso ⟨φ, h⟩)

theorem reverse_flagClass (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))) :
    ((fillingFlags T).hom α β).reverse (flagClass x) = flagClass x.reverse :=
  ((flagSystem T).components.restrict simplexPreord).reverse_cls (α := α) (β := β) (n := n) x

theorem degree_flagClass (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))) :
    ((fillingFlags T).hom α β).degree (flagClass x) = T.degree x.surface :=
  ((flagSystem T).components.restrict simplexPreord).degree_cls (α := α) (β := β) (n := n) x

/-- The numbers of the labels next to the open boundaries of a disc whose incoming boundaries are
numbered in their order along the disc, before the outgoing one if there is one. -/
def sideMark {N M : ℕ} (k : Fin N ⊕ Fin M) (s : Bool) : ℕ :=
  k.elim (fun k : Fin N => if s then if M = 0 ∧ k.1 + 1 = N then 0 else k.1 + 1 else k.1) fun _ =>
    if s then N else 0

variable (T α β) in
/-- The discs with flags whose open boundaries are numbered in their order along the disc and whose
line has degree `r`. -/
def discPart (r : ℤ) : ((fillingFlags T).hom α β).simplices.Subcomplex where
  obj c := {σ | ∃ x : FlaggedFamily T α.1 β.1 0 (Fin (c.unop.len + 1)),
    x.surface.IsPolygon sideMark ∧ T.degree x.surface = r ∧ flagClass x = σ}
  map θ := by
    rintro _ ⟨x, hx, h, rfl⟩
    refine ⟨x.pull id θ.unop.toOrderHom, ⟨hx.simplyConnectedSpace, fun {e e' s s'} he => ?_⟩,
      (T.degree_comap _ _).trans h, (map_flagClass θ.unop x).symm⟩
    show (x.surface.comap id).side e s = (x.surface.comap id).side e' s'
    rw [SurfaceFamily.side_comap, SurfaceFamily.side_comap, hx.side_eq he]

/-- A monotone map with a new least element, as a map of simplices. -/
def consMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom (FlaggedFamily.consHom θ.toOrderHom)

theorem map_consMap {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1)))
    [SimplyConnectedSpace x.surface.carrier] :
    ((fillingFlags T).hom α β).simplices.map (consMap θ).op (coneClass n (flagClass x)) =
      coneClass m (((fillingFlags T).hom α β).simplices.map θ.op (flagClass x)) := by
  rw [coneClass_flagClass, map_flagClass, map_flagClass, coneClass_flagClass, ← x.cone_pull]
  rfl

theorem consMap_δ (i : Fin (n + 2)) : consMap (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  induction j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

theorem δ_zero_coneClass (σ : ((fillingFlags T).hom α β).simplices _⦋n⦌) :
    ((fillingFlags T).hom α β).simplices.δ 0 (coneClass n σ) = σ := by
  obtain ⟨x, rfl⟩ := flagClass_surjective σ
  rw [coneClass_flagClass]
  refine (map_flagClass (SimplexCategory.δ 0) _).trans ?_
  obtain ⟨φ, h⟩ := x.exists_isIso_pull_id
  exact (congrArg flagClass (x.pull_cone_zero _ _ fun i => rfl)).trans (flagClass_eq_of_isIso h)

/-- The cones over surfaces that are not simply connected are degenerate. -/
theorem coneClass_of_not {x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))}
    (hx : ¬ SimplyConnectedSpace x.surface.carrier) : coneClass n (flagClass x) =
      ((fillingFlags T).hom α β).simplices.σ 0 (flagClass x) := by
  rw [coneClass_flagClass]
  refine Eq.symm ((map_flagClass (SimplexCategory.σ 0) _).trans ?_)
  obtain ⟨φ, h⟩ := x.cone.exists_isIso_pull_id
  have e : x.pull id (SimplexCategory.σ (n := n) 0).toOrderHom = x.cone.pull id .id :=
    FlaggedFamily.ext_flag rfl rfl (Fin.cases (if_neg hx).symm fun i =>
      congrArg x.flag (Fin.predAbove_zero_succ (i := i)))
  exact (congrArg flagClass e).trans (flagClass_eq_of_isIso h)

variable (α β) in
/-- The cones with the least filling system in front. -/
def flagCone (r : ℤ) :
    ((fillingFlags T).hom α β).Cone (discPart T α β r) where
  toFun := coneClass
  reverse_toFun n σ := by
    obtain ⟨x, rfl⟩ := flagClass_surjective σ
    rw [coneClass_flagClass, reverse_flagClass, reverse_flagClass, coneClass_flagClass]
    rfl
  toFun_mem_degenerate := by
    rintro n _ ⟨m, hm, θ, τ, rfl⟩
    obtain ⟨x, rfl⟩ := flagClass_surjective τ
    by_cases hx : SimplyConnectedSpace x.surface.carrier
    · exact ⟨m + 1, by omega, consMap θ, _, map_consMap θ x⟩
    · have h := map_flagClass θ x
      refine (congrArg (· ∈ _) ((congrArg (coneClass n) h).trans (coneClass_of_not hx))).mpr ?_
      exact ((fillingFlags T).hom α β).simplices.σ_mem_degenerate _ _
  δ_zero _ := δ_zero_coneClass
  toFun_mem := by
    rintro n _ ⟨x, hx, h, rfl⟩
    exact ⟨x.cone, hx, h, (coneClass_flagClass x).symm⟩
  δ_succ := by
    rintro n _ ⟨x, hx, h, rfl⟩ i
    have := hx.simplyConnectedSpace
    exact (congrArg (fun θ => ((fillingFlags T).hom α β).simplices.map (Quiver.Hom.op θ) _)
      (consMap_δ i).symm).trans (map_consMap (SimplexCategory.δ i) x)
  toFun_toFun := by
    rintro n _ ⟨x, hx, h, rfl⟩
    replace hx := hx.simplyConnectedSpace
    rw [coneClass_flagClass, coneClass_flagClass]
    have : ((fillingFlags T).hom α β).simplices.σ 0 (flagClass x.cone) = flagClass x.cone.cone := by
      refine (map_flagClass (SimplexCategory.σ 0) _).trans ?_
      obtain ⟨φ, h⟩ := x.cone.cone.exists_isIso_pull_id
      have e : x.cone.pull id (SimplexCategory.σ (n := n + 1) 0).toOrderHom =
          x.cone.cone.pull id .id :=
        FlaggedFamily.ext_flag rfl rfl (Fin.cases ((if_pos hx).trans (if_pos hx).symm) fun i =>
          congrArg x.cone.flag (Fin.predAbove_zero_succ (i := i)))
      exact (congrArg flagClass e).trans (flagClass_eq_of_isIso h)
    rw [← this]
    exact ((fillingFlags T).hom α β).simplices.σ_mem_degenerate _ _

end StatementNotions.OpenModuli

end
