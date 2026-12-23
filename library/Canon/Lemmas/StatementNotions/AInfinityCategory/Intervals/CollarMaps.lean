/-
Families of homeomorphisms and families of collar maps of intervals.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.IntervalMaps
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.GluingSquare

/-!
# Families of homeomorphisms and families of collar maps

Among the embeddings of intervals are the homeomorphisms, which are onto, and the collar maps.  A
collar map glues an interval on at one end and maps the result back by a homeomorphism that is the
identity away from this end; so it is an embedding that is the identity near the other end.  The
maps of either kind are contractible.

## Main definitions

* `PLBlob.homeomorphisms J J'`: the families of homeomorphisms.
* `PLBlob.collarMaps J`: the families of collar maps.

## Main results

* `PLBlob.homeomorphisms.exists_contraction`, `PLBlob.collarMaps.exists_contraction`: both are
  contractible.
* `PLBlob.collarMaps.exists_last`, `PLBlob.collarMaps.exists_first`: collar maps that make room for
  given collars.
-/

open CategoryTheory MonoidalCategory Set Simplicial Topology
open StatementNotions.SimplicialMonoid

universe w u

noncomputable section

/-- A contraction restricts to every subcomplex that it preserves. -/
def SSet.Homotopy.restrict {X : SSet.{u}} {v : X _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 X))
    (A : X.Subcomplex) (w : A.toSSet _⦋0⦌) (hw : w.1 = v)
    (hH : ∀ n (x : (A.toSSet ⊗ Δ[1]).obj n), (A.ι ▷ Δ[1] ≫ H.h).app n x ∈ A.obj n) :
    SSet.Homotopy (SSet.const w) (𝟙 A.toSSet) where
  h := SSet.Subcomplex.lift (A.ι ▷ Δ[1] ≫ H.h) <| by
    rintro n _ ⟨x, rfl⟩
    exact hH n x
  h₀ := (cancel_mono A.ι).1 <| (SSet.ι₀_comp_assoc A.ι H.h).trans <|
    (congrArg (A.ι ≫ ·) H.h₀).trans <| by subst hw; rfl
  h₁ := (cancel_mono A.ι).1 <| (SSet.ι₁_comp_assoc A.ι H.h).trans (congrArg (A.ι ≫ ·) H.h₁)
  rel := by
    ext n x
    exact x.1.2.elim

namespace PLBlob

/-- The families of **homeomorphisms** of `J` to `J'`: the embeddings that are onto. -/
def homeomorphisms (J J' : OneBall) : (intervalEmbeddings.{w} ∅ J J').Subcomplex where
  obj _ := {F | ∀ p, Function.Surjective (F.down.1 p)}
  map _ _ hF _ := hF _

/-- The families of **collar maps** of `J`: the embeddings that are the identity near one of the
ends.  At the other end they make room for a collar. -/
def collarMaps (J : OneBall) : (intervalEmbeddings.{w} ∅ J J).Subcomplex where
  obj _ := {F | ∀ p, (∀ᶠ u in 𝓝 J.first, F.down.1 p u = u) ∨ ∀ᶠ u in 𝓝 J.last, F.down.1 p u = u}
  map _ _ hF _ := hF _

namespace intervalEmbeddings

variable {J J' : OneBall} {n : SimplexCategoryᵒᵖ}

/-- The contraction does not change an embedding at the points where it agrees with the affine
homeomorphism. -/
theorem contraction_apply (x : (intervalEmbeddings.{w} ∅ J J' ⊗ Δ[1]).obj n)
    (p : stdSimplex ℝ (Fin (n.unop.len + 1))) (u : J.carrier)
    (h : x.1.down.1 p u = (OneBall.param J').1 ((OneBall.param J).1.symm u)) :
    (((contraction ∅ J J').h.app n x).down.1 p u : J'.carrier) =
      (OneBall.param J').1 ((OneBall.param J).1.symm u) := by
  refine congrArg (OneBall.param J').1 (Subtype.ext ?_)
  have h' : (OneBall.param J').1.symm (x.1.down.1 p ((OneBall.param J).1
      ((OneBall.param J).1.symm u))) = (OneBall.param J).1.symm u := by
    rw [(OneBall.param J).1.apply_symm_apply, h, (OneBall.param J').1.symm_apply_apply]
  change max (((OneBall.param J).1.symm u : ℝ) - height x.2 p) (min (((OneBall.param J').1.symm
    (x.1.down.1 p ((OneBall.param J).1 ((OneBall.param J).1.symm u))) : ℝ)) (_ + height x.2 p)) = _
  have ht := (height x.2 p).2.1
  rw [h', min_eq_left (le_add_of_nonneg_right ht), max_eq_right (sub_le_self _ ht)]

/-- An embedding is onto if and only if it preserves the ends. -/
theorem surjective_iff (σ : (intervalEmbeddings.{w} ∅ J J').obj n)
    (p : stdSimplex ℝ (Fin (n.unop.len + 1))) : Function.Surjective (σ.down.1 p) ↔
      σ.down.1 p J.first = J'.first ∧ σ.down.1 p J.last = J'.last := by
  have hm := (σ.down.2.2.1 p).monotone
  refine ⟨fun h => ⟨?_, ?_⟩, fun h y => ?_⟩
  · obtain ⟨x, hx⟩ := h J'.first
    exact le_antisymm ((hm x.2.1).trans hx.le) (σ.down.1 p J.first).2.1
  · obtain ⟨x, hx⟩ := h J'.last
    exact le_antisymm (σ.down.1 p J.last).2.2 (hx.ge.trans (hm x.2.2))
  · have : PreconnectedSpace J.carrier := Subtype.preconnectedSpace isPreconnected_Icc
    exact mem_range_of_exists_le_of_exists_ge
      (σ.down.2.1.continuous_uncurry.comp (Continuous.prodMk_right p))
      ⟨J.first, h.1.le.trans y.2.1⟩ ⟨J.last, y.2.2.trans h.2.ge⟩

end intervalEmbeddings

/-- The homeomorphisms of an interval to another are contractible. -/
theorem homeomorphisms.exists_contraction (J J' : OneBall) :
    ∃ v, Nonempty (SSet.Homotopy (SSet.const v) (𝟙 (homeomorphisms.{w} J J').toSSet)) := by
  have h0 : (OneBall.param J').1 ((OneBall.param J).1.symm J.first) = J'.first :=
    OneBall.map_first (⟨_, OneBall.monotone_symm (OneBall.param J)⟩ ≫ OneBall.param J')
  have h1 : (OneBall.param J').1 ((OneBall.param J).1.symm J.last) = J'.last :=
    OneBall.map_last (⟨_, OneBall.monotone_symm (OneBall.param J)⟩ ≫ OneBall.param J')
  let v : (homeomorphisms.{w} J J').toSSet _⦋0⦌ :=
    ⟨(intervalEmbeddings.fromUnit ∅ J J').app _ (ULift.up 1), fun p =>
      (intervalEmbeddings.surjective_iff _ p).2 ⟨h0, h1⟩⟩
  refine ⟨v, ⟨(intervalEmbeddings.contraction ∅ J J').restrict _ v rfl fun n x p => ?_⟩⟩
  let y := ((homeomorphisms J J').ι ▷ Δ[1]).app n x
  obtain ⟨h0', h1'⟩ := (intervalEmbeddings.surjective_iff _ p).1 (x.1.2 p)
  exact (intervalEmbeddings.surjective_iff _ p).2
    ⟨(intervalEmbeddings.contraction_apply y p _ (h0'.trans h0.symm)).trans h0,
      (intervalEmbeddings.contraction_apply y p _ (h1'.trans h1.symm)).trans h1⟩

/-- The collar maps of an interval are contractible. -/
theorem collarMaps.exists_contraction (J : OneBall) :
    ∃ v, Nonempty (SSet.Homotopy (SSet.const v) (𝟙 (collarMaps.{w} J).toSSet)) := by
  have h (u : J.carrier) : (OneBall.param J).1 ((OneBall.param J).1.symm u) = u :=
    (OneBall.param J).1.apply_symm_apply u
  let v : (collarMaps.{w} J).toSSet _⦋0⦌ :=
    ⟨(intervalEmbeddings.fromUnit ∅ J J).app _ (ULift.up 1), fun _ => .inl (.of_forall h)⟩
  refine ⟨v, ⟨(intervalEmbeddings.contraction ∅ J J).restrict _ v rfl fun n x p => ?_⟩⟩
  have key (u : J.carrier) (hu : x.1.1.down.1 p u = u) := (intervalEmbeddings.contraction_apply
    (((collarMaps J).ι ▷ Δ[1]).app n x) p u (hu.trans (h u).symm)).trans (h u)
  exact (x.1.2 p).imp (.mono · key) (.mono · key)

/-- Gluing collars on and mapping the result back by a homeomorphism restricts to an embedding. -/
theorem intervalEmbeddings.exists_restriction {a' a b b' : ℝ} (ha : a' ≤ a) (hab : a < b)
    (hb : b ≤ b') (s : OneBall.mk (ha.trans_lt (hab.trans_le hb)) ⟶ .mk hab) :
    ∃ φ : (intervalEmbeddings.{w} ∅ (.mk hab) (.mk hab)) _⦋0⦌,
      ∀ p (u : Icc a b) (v : Icc a' b'), (u : ℝ) = v → φ.down.1 p u = s.1 v :=
  ⟨⟨fun _ => s.1 ∘ inclusion (Icc_subset_Icc ha hb),
    (s.1.isPL.comp (isPL_inclusion (Icc_subset_Icc ha hb))).isPLFamily, fun _ _ _ huv =>
      s.2.strictMono_of_injective (EquivLike.injective s.1) (show (_ : ℝ) < _ from huv),
    fun _ _ h => h.elim⟩, fun _ _ _ h => congrArg s.1 (Subtype.ext h)⟩

/-- Every homeomorphism is a vertex of the simplicial set of homeomorphisms. -/
theorem homeomorphisms.exists_vertex {J J' : OneBall} (f : J ⟶ J') :
    ∃ φ : (homeomorphisms.{w} J J').toSSet _⦋0⦌, ∀ p u, φ.1.down.1 p u = f.1 u := by
  obtain ⟨φ, hφ⟩ := intervalEmbeddings.exists_vertex (empty_subset _) f
  exact ⟨⟨φ, fun p => (funext (hφ p) : φ.down.1 p = f.1) ▸ f.1.surjective⟩, hφ⟩

/-- There is a collar map that makes room for a given collar at the last end. -/
theorem collarMaps.exists_last {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    ∃ (s : OneBall.mk (hab.trans_le hbc) ⟶ .mk hab) (φ : (collarMaps.{w} (.mk hab)).toSSet _⦋0⦌),
      ∀ p (u : Icc a b) (v : Icc a c), (u : ℝ) = v → φ.1.down.1 p u = s.1 v := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  obtain ⟨e⟩ := OneBall.nonempty_hom (.mk (hmb.trans_le hbc)) (.mk hmb)
  obtain ⟨s, hs, -⟩ := OneBall.exists_glue ham (hmb.trans_le hbc) ham hmb (𝟙 _) e
  obtain ⟨φ, hφ⟩ := intervalEmbeddings.exists_restriction le_rfl hab hbc s
  refine ⟨s, ⟨φ, fun p => .inl ?_⟩, hφ⟩
  filter_upwards [(continuous_subtype_val.tendsto _).eventually_lt_const ham] with u hu
  exact (hφ p u ⟨u, u.2.1, u.2.2.trans hbc⟩ rfl).trans
    (Subtype.ext (hs ⟨u, u.2.1, hu.le⟩ ⟨u, _⟩ rfl).symm)

/-- There is a collar map that makes room for a given collar at the first end. -/
theorem collarMaps.exists_first {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    ∃ (s : OneBall.mk (hab.trans_lt hbc) ⟶ .mk hbc) (φ : (collarMaps.{w} (.mk hbc)).toSSet _⦋0⦌),
      ∀ p (u : Icc b c) (v : Icc a c), (u : ℝ) = v → φ.1.down.1 p u = s.1 v := by
  obtain ⟨m, hbm, hmc⟩ := exists_between hbc
  obtain ⟨e⟩ := OneBall.nonempty_hom (.mk (hab.trans_lt hbm)) (.mk hbm)
  obtain ⟨s, -, hs⟩ := OneBall.exists_glue (hab.trans_lt hbm) hmc hbm hmc e (𝟙 _)
  obtain ⟨φ, hφ⟩ := intervalEmbeddings.exists_restriction hab hbc le_rfl s
  refine ⟨s, ⟨φ, fun p => .inr ?_⟩, hφ⟩
  filter_upwards [(continuous_subtype_val.tendsto _).eventually_const_lt hmc] with u hu
  exact (hφ p u ⟨u, hab.trans u.2.1, u.2.2⟩ rfl).trans
    (Subtype.ext (hs ⟨u, hu.le, u.2.2⟩ ⟨u, _⟩ rfl).symm)

end PLBlob

end
