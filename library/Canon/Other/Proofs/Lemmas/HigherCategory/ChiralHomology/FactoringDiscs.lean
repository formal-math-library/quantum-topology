import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BallDiscsEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscImages
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Discs factoring through given ones

For a framed embedding `j` of discs, the families factoring through `j` by rectilinear embeddings
are, up to homotopy, all families landing in the range of `j`.

## Main definitions

* `Canon.FramedEmbeddingFamily.factoring`

## Main results

* `Canon.FramedEmbeddingFamily.isWeakEquivalence_factoring`
-/

open CategoryTheory Set Metric Simplicial Opposite
open scoped unitInterval

namespace Canon

/-- A rectilinear family is known from the framed embeddings it gives. -/
theorem BallDiscs.ofRectilinear_injective {n l : ℕ} {X Y : SegalGamma} :
    Function.Injective (BallDiscs.ofRectilinear : RectilinearFamily n X Y l → _) := fun f f' h ↦ by
  have hm : f.map = f'.map := by
    rw [← map_ofRectilinear f, ← map_ofRectilinear f', h]
  have hc : f.centre = f'.centre := by
    rw [← centre_ofRectilinear f, ← centre_ofRectilinear f', h]
  refine RectilinearFamily.ext hm hc (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  by_cases hi : f.map.toFun i = none
  · rw [f.radius_of_none i hi, f'.radius_of_none i (hm ▸ hi)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [f.radius_of_dim_zero rfl i, f'.radius_of_dim_zero rfl i]
  have key : ∀ (d : BallDiscs.Family n X Y l), d = ofRectilinear f' →
      ∀ hd, (d.disc i hd).homotopy
        ((((0 : Fin 1), (⟨0, mem_ball_self one_pos⟩ : Disc n)), s), 1) =
          f'.radius i s ^ ((1 : I) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rintro d rfl hd
    exact homotopy_ofRectilinear f' i hd _ s 1
  have h' := key _ h (by rwa [map_ofRectilinear])
  rw [homotopy_ofRectilinear] at h'
  simpa using congrFun (congrFun h' ⟨0, hn⟩) ⟨0, hn⟩

namespace FramedEmbeddingFamily

variable {n k c l l' : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : FramedSubmanifold n E} (j : FramedEmbeddingFamily M c 0)

/-- The composite of discs with a constant family, over any simplex. -/
noncomputable def precompConst (f : RectilinearFamily n (SegalGamma.mk k) (SegalGamma.mk c) l)
    (hf : f.IsActive) : FramedEmbeddingFamily M k l :=
  FramedEmbeddingFamily.precomp (X := SegalGamma.mk k) (Y := SegalGamma.mk c)
    (j.comap (ContinuousMap.const _ base)) f hf

theorem precompConst_comap (f : RectilinearFamily n (SegalGamma.mk k) (SegalGamma.mk c) l)
    (hf : f.IsActive) (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (j.precompConst f hf).comap u = j.precompConst (f.comap u) (hf.comap u) :=
  rfl

variable (k)

/-- The families of `k` discs factoring through `j` by rectilinear embeddings. -/
def factoring : (space M k).Subcomplex where
  obj L := {g | ∃ f hf, g = j.precompConst (k := k) (l := L.unop.len) f hf}
  map u := by
    rintro g ⟨f, hf, rfl⟩
    exact ⟨_, _, precompConst_comap j f hf (TopologicalSimplex.map u.unop)⟩

/-- A condition on maps of pointed sets: no disc is forgotten. -/
abbrev IsActiveMap {X Y : SegalGamma} (m : X ⟶ Y) : Prop := ∀ i, m.toFun i ≠ none

/-- Composition with `j`, into the families landing in its range. -/
noncomputable def composeMap :
    BallDiscs.familySpace n (SegalGamma.mk k) (SegalGamma.mk c) IsActiveMap ⟶
      (landing M k (range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) : SSet.{0}) where
  app _ := ↾fun d ↦ ⟨compose j d.1 d.2, fun _ _ _ ↦ ⟨(_, _), rfl⟩⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun d ↦
    Subtype.ext (compose_comap j d.1 d.2 _)

theorem isIso_composeMap : IsIso (composeMap k j) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun L ↦ (isIso_iff_bijective _).2 ⟨fun d d' h ↦ Subtype.ext
    (compose_injective j d.2 d'.2 (congrArg Subtype.val h)), fun g ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := exists_compose_eq j g.1 g.2
  exact ⟨⟨d, hd⟩, Subtype.ext h⟩

theorem compose_ofRectilinear (f : RectilinearFamily n (SegalGamma.mk k) (SegalGamma.mk c) l)
    (hf : f.IsActive) (hd : IsActiveMap (BallDiscs.ofRectilinear f).map) :
    compose j (BallDiscs.ofRectilinear f) hd = j.precompConst f hf := by
  have ht : ∀ i, composeTarget (BallDiscs.ofRectilinear f) hd i = f.target hf i := fun i ↦
    Option.some_injective _ ((map_eq_composeTarget _ hd i).symm.trans
      ((congrArg (fun m ↦ m.toFun i) (BallDiscs.map_ofRectilinear f)).trans
        (f.map_eq_target hf i)))
  have hy : ∀ i x s, innerPoint (BallDiscs.ofRectilinear f) hd i x s = f.embed hf i x s :=
    fun i x s ↦ Subtype.ext (BallDiscs.toFun_ofRectilinear f i (hd i) x s)
  refine FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
    (ContinuousMap.ext fun ⟨⟨⟨i, x⟩, s⟩, t⟩ ↦ ?_)
  · show j.toFun _ (innerPoint _ hd i x s) base = j.toFun (f.target hf i) (f.embed hf i x s) base
    rw [ht, hy]
  · show j.homotopy (((composeTarget _ hd i, innerPoint _ hd i x s), base), t) *
        ((BallDiscs.ofRectilinear f).disc i (hd i)).homotopy ((((0 : Fin 1), x), s), t) =
      f.radius i s ^ (t : ℝ) • j.homotopy (((f.target hf i, f.embed hf i x s), base), t)
    rw [ht, hy, BallDiscs.homotopy_ofRectilinear, Matrix.mul_smul, Matrix.mul_one]

theorem factoring_le_landing :
    factoring k j ≤ landing M k (range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) := by
  rintro L g ⟨f, hf, rfl⟩ i x s
  exact ⟨(_, _), rfl⟩

/-- The rectilinear families give those factoring through `j`. -/
noncomputable def toFactoring :
    BallDiscs.rectilinearSpace n (SegalGamma.mk k) (SegalGamma.mk c) IsActiveMap ⟶
      (factoring k j : SSet.{0}) where
  app _ := ↾fun f ↦ ⟨j.precompConst f.1 f.2, f.1, f.2, rfl⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun f ↦
    Subtype.ext (precompConst_comap j f.1 f.2 _).symm

theorem toFactoring_comp_homOfLe :
    toFactoring k j ≫ SSet.Subcomplex.homOfLE (factoring_le_landing k j) =
      BallDiscs.ofRectilinearMap n _ _ IsActiveMap ≫ composeMap k j :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    Subtype.ext (compose_ofRectilinear k j f.1 f.2 _).symm

theorem isIso_toFactoring : IsIso (toFactoring k j) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun L ↦ (isIso_iff_bijective _).2 ⟨fun f f' h ↦ Subtype.ext
    (BallDiscs.ofRectilinear_injective ?_), fun g ↦ ?_⟩
  · refine compose_injective j (fun i ↦ ?_) (fun i ↦
      ?_) ((compose_ofRectilinear k j f.1 f.2 _).trans
      ((congrArg Subtype.val h).trans (compose_ofRectilinear k j f'.1 f'.2 _).symm))
    · rw [BallDiscs.map_ofRectilinear]; exact f.2 i
    · rw [BallDiscs.map_ofRectilinear]; exact f'.2 i
  · obtain ⟨f, hf, hg⟩ := g.2
    exact ⟨⟨f, hf⟩, Subtype.ext hg.symm⟩

/-- The families factoring through `j` are up to homotopy those landing in its range. -/
theorem isWeakEquivalence_factoring :
    IsWeakEquivalence (SSet.Subcomplex.homOfLE (factoring_le_landing k j)) := by
  have := isIso_toFactoring k j
  have := isIso_composeMap k j
  refine (IsWeakEquivalence.of_isIso (toFactoring k j)).comp_iff_right.1 ?_
  rw [toFactoring_comp_homOfLe]
  exact (BallDiscs.isWeakEquivalence_ofRectilinearMap _ _ _ _).comp (.of_isIso _)

end FramedEmbeddingFamily

end Canon
