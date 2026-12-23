import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscImages
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.EmbeddingDiscMap

/-!
# Discs in the member of an open subset as framed embeddings landing in it

For an open subset of a framed manifold in `ℝ^N × ℝ^n` the space of finite sets of discs in its
member over the point is the space of framed embeddings of discs landing in it, compatibly with
inclusions of open subsets.

## Main definitions

* `Canon.FramedSubmanifold.discSpaceIsoLanding`: the isomorphism.

## Main results

* `Canon.FramedSubmanifold.discSpaceIsoLanding_naturality`
-/

open CategoryTheory Opposite Set Simplicial
open scoped unitInterval

namespace Canon

variable {n N l l' k : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  {U V : TopologicalSpace.Opens M.carrier}

namespace FramedEmbeddingFamily

/-- One disc of a family of framed embeddings. -/
noncomputable def oneDisc (j : FramedEmbeddingFamily M k l) (i : Fin k) :
    FramedEmbeddingFamily M 1 l where
  toFun _ := j.toFun i
  homotopy := j.homotopy.comp ⟨fun q ↦ (((i, q.1.1.2), q.1.2), q.2), by fun_prop⟩
  smooth _ := j.smooth i
  injective s p q h := Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (congrArg Prod.snd (j.injective s (a₁ := (i, p.2)) (a₂ := (i, q.2)) h) :)
  det_ne_zero q := j.det_ne_zero _
  homotopy_zero p := j.homotopy_zero _
  homotopy_one _ x s a := j.homotopy_one i x s a

/-- A family landing in an open subset as discs in its member. -/
noncomputable def toMemberDiscs (j : FramedEmbeddingFamily M k l)
    (hj : ∀ i x s, j.toFun i x s ∈ U) :
    DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ M.openMember U) (SegalGamma.mk k) l where
  map := SegalGamma.sumMap k
  base := ContinuousMap.const _ Bordism.point₀
  disc i _ := (j.oneDisc i).toDiscMap
  inside i _ _ _ := (j.oneDisc i).liesIn_toDiscMap (fun x s ↦ hj i x s) _
  disjoint i i' _ _ hne _ x y s h :=
    hne (congrArg Prod.fst (j.injective s (a₁ := (i, x)) (a₂ := (i', y))
      (Subtype.ext (Function.LeftInverse.injective Bordism.projLinear_inclLinear h))))

variable (d : DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ M.openMember U) (SegalGamma.mk k) l)
  (hd : ∀ i, d.map.toFun i ≠ none)

theorem liesIn_disc (i : Fin k) : (d.disc i (hd i)).LiesIn (M.openMember U) d.base :=
  d.inside i (hd i) _ (Option.some_get (Option.isSome_iff_ne_none.2 (hd i))).symm

/-- Discs in the member of an open subset, none forgotten, as a family of framed embeddings. -/
noncomputable def ofMemberDiscs : FramedEmbeddingFamily M k l where
  toFun i := (liesIn_disc d hd i).under
  homotopy := ⟨fun q ↦ (d.disc q.1.1.1 (hd _)).homotopy ((q.1.1.2, q.1.2), q.2), by
    have h : Continuous fun r : Fin k × ((Disc n × TopologicalSimplex l) × I) ↦
        (d.disc r.1 (hd _)).homotopy r.2 :=
      continuous_prod_of_discrete_left.2 fun i ↦ (d.disc i (hd i)).homotopy.continuous
    exact h.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd))⟩
  smooth i := ((d.disc i (hd i)).toEmbedding (liesIn_disc d hd i)).smooth 0
  injective s := by
    rintro ⟨i, x⟩ ⟨i', y⟩ h
    have h' : (d.disc i (hd i)).toFun x s = (d.disc i' (hd i')).toFun y s := by
      rw [← (liesIn_disc d hd i).inclLinear_under, ← (liesIn_disc d hd i').inclLinear_under]
      exact congrArg (fun v : M.carrier ↦ Bordism.inclLinear n N v.1) h
    by_cases hii : i = i'
    · subst hii
      exact Prod.ext rfl ((d.disc i (hd i)).injective s h')
    · refine absurd h' (d.disjoint i i' _ _ hii ?_ x y s)
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hd i)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hd i')
      exact ha.trans ((congrArg some (Subsingleton.elim (α := Fin 1) a b)).trans hb.symm)
  det_ne_zero q := (d.disc q.1.1.1 (hd _)).det_ne_zero _
  homotopy_zero p := (d.disc p.1.1 (hd _)).homotopy_zero _
  homotopy_one i x s a := ((d.disc i (hd i)).toEmbedding (liesIn_disc d hd i)).homotopy_one 0 x s a

end FramedEmbeddingFamily

namespace FramedSubmanifold

variable (M) (U) (k)

/-- Discs in the member of an open subset are framed embeddings landing in it. -/
noncomputable def discSpaceIsoLanding :
    (M.openMember U).discSpace (SegalGamma.mk k) ≅
      (FramedEmbeddingFamily.landing M k (U : Set M.carrier) : SSet.{0}) where
  hom :=
    { app := fun _ ↦ ↾fun d ↦ ⟨FramedEmbeddingFamily.ofMemberDiscs d.1 d.2,
        fun i x s ↦ (FramedEmbeddingFamily.liesIn_disc d.1 d.2 i).under_mem x s⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subtype.ext (FramedEmbeddingFamily.ext rfl (ContinuousMap.ext fun _ ↦ rfl)) }
  inv :=
    { app := fun _ ↦ ↾fun j ↦ ⟨FramedEmbeddingFamily.toMemberDiscs j.1 j.2,
        fun _ ↦ Option.some_ne_none _⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun d ↦ by
    refine Subtype.ext (DiscsInMembers.ext ?_ ?_ ?_)
    · refine SegalGamma.hom_ext fun i ↦ ?_
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (d.2 i)
      exact (congrArg some (Subsingleton.elim (α := Fin 1) _ _)).trans ha.symm
    · exact ContinuousMap.ext fun _ ↦ (Bordism.eq_point₀ _).symm
    · intro i h₁ h₂
      exact DiscMap.ext (funext fun x ↦ funext fun s ↦
        (FramedEmbeddingFamily.liesIn_disc d.1 d.2 i).inclLinear_under x s)
        (ContinuousMap.ext fun _ ↦ rfl))
  inv_hom_id := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun j ↦ by
    refine Subtype.ext (FramedEmbeddingFamily.ext (funext fun i ↦ funext fun x ↦ funext fun s ↦ ?_)
      (ContinuousMap.ext fun _ ↦ rfl))
    exact FramedSubmanifold.underPoint_inclLinear rfl)

variable {M} {U} {k}

/-- The isomorphism is natural for inclusions of open subsets. -/
theorem discSpaceIsoLanding_naturality (h : U ≤ V) :
    (discSpaceIsoLanding k M U).hom ≫
        Subfunctor.homOfLe (FramedEmbeddingFamily.landing_mono (M := M) (k := k)
          (show (U : Set M.carrier) ⊆ V from h)) =
      FramedMember.discSpaceMap (M.openMember_isOpenPart h) (SegalGamma.mk k) ≫
        (discSpaceIsoLanding k M V).hom :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext (FramedEmbeddingFamily.ext rfl rfl))

end FramedSubmanifold

end Canon
