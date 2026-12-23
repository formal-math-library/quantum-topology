import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceMoved
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMap
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMoved
import Canon.Lemmas.Tangle.Higher.BordStabilisation

/-!
# Moving a tuple of framed bordisms

A tuple of framed bordisms moves entry by entry, with given first coordinates for each entry.
The moved entries stay disjoint, and the move does not see the representatives of the entries.
At the stages of the sequence of tangles the first coordinates are the squashed centres of the
standard gaps of the cells, which do not change from one stage to the next.

## Main definitions and results

* `HigherTangle.Bridge.movedTuple`, `HigherTangle.Bridge.movedTuple_apply`: the moved tuple.
* `HigherTangle.Bridge.movedTuple_spatial`, `HigherTangle.Bridge.movedTuple_zero`: naturality
  in the simplex and the beginning.
* `HigherTangle.Bridge.stageTupleMove`, `HigherTangle.Bridge.stageTupleMove_succ`: the move at a
  stage and its compatibility with the next one.
-/

open CategoryTheory Opposite Bundle

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {k l l' n q r M : ℕ} {a : Fin k → ℕ}

/-- The manifold under a moved entry consists of the moved points. -/
theorem mem_support_movedEntry
    (σ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r k k a l) (c : Fin (l + 1) → ℝ) (ν : ℕ → ℝ) (hkq : k ≤ q) (hM : q + r ≤ M)
    {y : TotalInf k l}
    (hy : y ∈ GraphInf.support _ _ (movedEntry σ c ν hkq hM).graphInf) :
    ∃ x : σ.M,
      (mix q (moveTime c x.1.2.2) ν (squash ∘ squash) (extendZero r x.1.1), x.1.2) = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, w, rfl⟩ := (mem_graphInf_movedEntry σ c ν hkq hM).1 hz
  exact ⟨x, rfl⟩

variable (hkq : k ≤ q) (ν : Fin n → ℕ → ℝ) (c : Fin (l + 1) → ℝ)
  (p : StableStrTuple (EuclideanSpace ℝ (Fin k))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k n a l)

/-- The moved entries of a tuple are again disjoint entries of a tuple. -/
theorem exists_movedTuple :
    ∃ p' : StableStrTuple (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k n a l,
      p'.1.1 = p.1.1 ∧ ∀ β {r M : ℕ} (σ : StrSimplex (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) r k k a l) (hM : q + r ≤ M),
        σ.graphInf = p.1.2 β →
          p'.1.2 β = (movedEntry σ c (ν β) hkq hM).graphInf := by
  obtain ⟨r, h⟩ := p.2.1
  choose σ hI hG using h
  refine ⟨⟨(p.1.1, fun β => (movedEntry (σ β) c (ν β) hkq (le_refl (q + r))).graphInf),
    ⟨q + r, fun β => ⟨movedEntry (σ β) c (ν β) hkq (le_refl (q + r)), hI β, rfl⟩⟩, ?_⟩,
    rfl, fun β r' M τ hM hτ =>
      graphInf_movedEntry_congr c (ν β) ((hG β).trans hτ.symm) hkq le_rfl hM fun i _ => rfl⟩
  refine fun β γ hne => Set.disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨x, hx⟩ := mem_support_movedEntry (σ β) c (ν β) hkq le_rfl hy
  obtain ⟨x', hx'⟩ := mem_support_movedEntry (σ γ) c (ν γ) hkq le_rfl hy'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hx.trans hx'.symm)
  dsimp only at h1 h2
  rw [h2] at h1
  have he : x.1.toInf = x'.1.toInf :=
    Prod.ext (eq_of_mix_eq (r := r) (moveTime_mem c _) strictMono_squash_squash
      (fun i hi => (extendZero_of_le _ hi).trans (extendZero_of_le _ hi).symm) h1) h2
  have hs : ∀ δ (z : (σ δ).M), z.1.toInf ∈ GraphInf.support _ _ (p.1.2 δ) := fun δ z => by
    rw [← hG δ, GraphInf.support, (σ δ).image_graphInf]
    exact ⟨z.1, z.2, rfl⟩
  exact Set.disjoint_left.1 (p.2.2 hne) (hs β x) (he ▸ hs γ x')

/-- The moved tuple. -/
noncomputable def movedTuple : StableStrTuple (EuclideanSpace ℝ (Fin k))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k n a l :=
  (exists_movedTuple hkq ν c p).choose

/-- The intervals of a moved tuple are those of the tuple. -/
theorem movedTuple_I : (movedTuple hkq ν c p).1.1 = p.1.1 :=
  (exists_movedTuple hkq ν c p).choose_spec.1

/-- An entry of the moved tuple is the moved entry, in any representative. -/
theorem movedTuple_apply {β : Fin n} {σ : StrSimplex (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) r k k a l}
    (hσ : σ.graphInf = p.1.2 β) (hM : q + r ≤ M) :
    (movedTuple hkq ν c p).1.2 β = (movedEntry σ c (ν β) hkq hM).graphInf :=
  (exists_movedTuple hkq ν c p).choose_spec.2 β σ hM hσ

/-- Only the first `q` coordinates of the centres matter. -/
theorem movedTuple_congr {ν' : Fin n → ℕ → ℝ} (h : ∀ β, ∀ i < q, ν β i = ν' β i) :
    movedTuple hkq ν c p = movedTuple hkq ν' c p := by
  refine Subtype.ext (Prod.ext ((movedTuple_I hkq ν c p).trans (movedTuple_I hkq ν' c p).symm)
    (funext fun β => ?_))
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  rw [movedTuple_apply hkq ν c p hG le_rfl, movedTuple_apply hkq ν' c p hG le_rfl]
  exact graphInf_movedEntry_congr c (ν β) rfl hkq le_rfl le_rfl (h β)

/-- **The move restricts along the maps of extended simplices.** -/
theorem movedTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) :
    (movedTuple hkq ν c p).spatial f = movedTuple hkq ν (c ∘ f) (p.spatial f) := by
  refine Subtype.ext (Prod.ext ((congrArg (fun I i => IntSimplex.spatial f (I i))
    (movedTuple_I hkq ν c p)).trans (movedTuple_I hkq ν (c ∘ f) (p.spatial f)).symm)
    (funext fun β => ?_))
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  have hf : (σ.spatial f).graphInf = (p.spatial f).1.2 β := by
    rw [σ.graphInf_spatial f, hG]
    rfl
  change GraphInf.map f ⁻¹' (movedTuple hkq ν c p).1.2 β = _
  rw [movedTuple_apply hkq ν c p hG le_rfl, movedTuple_apply hkq ν _ _ hf le_rfl,
    graphInf_movedEntry_spatial c (ν β) f hkq le_rfl]

/-- **At the beginning the tuple has not moved.** -/
theorem movedTuple_zero : movedTuple hkq ν (fun _ => 0) p = p := by
  refine Subtype.ext (Prod.ext (movedTuple_I hkq ν _ p) (funext fun β => ?_))
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  rw [movedTuple_apply hkq ν _ p hG le_rfl,
    graphInf_movedEntry_zero (fun _ => 0) (ν β) hkq le_rfl fun _ => rfl, hG]

/-- The move does not see an equality of indices that keeps the centres. -/
theorem movedTuple_map_eqToHom {X Y : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ} (h : X = Y)
    {L : SimplexCategoryᵒᵖ} (p : ((Functor.uncurry.obj (PBordFrGamma k k)).obj X).obj L)
    (t : Fin (L.unop.len + 1) → ℝ) (νX : Fin X.1 → ℕ → ℝ) (νY : Fin Y.1 → ℕ → ℝ)
    (hν : ∀ β, ∀ i < q, νX β i = νY (Fin.cast (congrArg Prod.fst h) β) i) :
    ((Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom h)).app L (movedTuple hkq νX t p) =
      movedTuple hkq νY t (((Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom h)).app L p) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact movedTuple_congr hkq νX t p hν

section Stage

/-- The squashed centres of the standard gaps of the cell of an entry. -/
noncomputable def levelCentre {K : Fin (M + k) → SimplexCategory}
    (β : Fin (DeltaN.numCells ((headIndex M k).obj K))) : ℕ → ℝ :=
  squash ∘ centreOf (K := fun i => (K i).len) ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm β)

/-- Cells with the same number have the same coordinates when an entry `⦋1⦌` is put in. -/
theorem cellEquiv_symm_insertIndex (K : Fin (M + k) → SimplexCategory)
    (β : Fin (DeltaN.numCells ((headIndex M k).obj K)))
    (β' : Fin (DeltaN.numCells ((headIndex (M + 1) k).obj ((insertIndex M k).obj K))))
    (h : (β : ℕ) = β') (i : Fin M) :
    (((DeltaN.cellEquiv ((headIndex (M + 1) k).obj ((insertIndex M k).obj K))).symm β'
      i.castSucc : Fin _) : ℕ) = ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm β i : Fin _) := by
  let K' := (insertIndex M k).obj K
  have h1 : ((headIndex (M + 1) k).obj K' (Fin.last M)).len = 1 := by
    simp [K', headIndex, insertIndex, selectIndex, Fin.lastCases_last]
  have hdrop : (dropLastIndex M).obj ((headIndex (M + 1) k).obj K') = (headIndex M k).obj K := by
    funext j
    simp [K', dropLastIndex, headIndex, insertIndex, selectIndex, Fin.addCases_left,
      Fin.lastCases_castSucc]
  generalize hc : (DeltaN.cellEquiv ((headIndex (M + 1) k).obj K')).symm β' = c'
  have hv := cellEquiv_val_dropLast h1 c'
  rw [← hc, Equiv.apply_symm_apply, hc, ← h] at hv
  have key : ∀ (I : Fin M → SimplexCategory)
      (_ : (dropLastIndex M).obj ((headIndex (M + 1) k).obj K') = I)
      (b : Fin (DeltaN.numCells I)),
      b.val = (DeltaN.cellEquiv _ (fun i => c' i.castSucc) :
        Fin (DeltaN.numCells ((dropLastIndex M).obj ((headIndex (M + 1) k).obj K')))).val →
      (c' i.castSucc).val = ((DeltaN.cellEquiv I).symm b i).val := by
    rintro I rfl b hb
    exact (congrArg (fun e : DeltaN.Cell ((dropLastIndex M).obj ((headIndex (M + 1) k).obj K')) =>
      ((e i : Fin _) : ℕ)) ((congrArg (DeltaN.cellEquiv _).symm (Fin.ext hb)).trans
        ((DeltaN.cellEquiv _).symm_apply_apply _))).symm
  exact key _ hdrop β hv

/-- Putting in an entry `⦋1⦌` keeps the centres. -/
theorem levelCentre_insertIndex {K : Fin (M + k) → SimplexCategory}
    (β : Fin (DeltaN.numCells ((headIndex M k).obj K)))
    (β' : Fin (DeltaN.numCells ((headIndex (M + 1) k).obj ((insertIndex M k).obj K))))
    (h : (β : ℕ) = β') {i : ℕ} (hi : i < M) :
    levelCentre (K := (insertIndex M k).obj K) β' i = levelCentre β i := by
  simp only [levelCentre, centreOf, Function.comp_apply, dif_pos hi, dif_pos (Nat.lt_succ_of_lt hi)]
  exact congrArg (fun e : ℕ => squash (4 * (e : ℝ)))
    (cellEquiv_symm_insertIndex K β β' h ⟨i, hi⟩)

variable {m : ℕ} (K₀ : Fin (m + k) → SimplexCategory)

/-- The move of the tuples at the stage `k + r`. -/
noncomputable def stageTupleMove (r : ℕ) (L : SimplexCategoryᵒᵖ)
    (p : (stageTuples K₀ (k + r)).obj L) (t : Fin (L.unop.len + 1) → ℝ) :
    (stageTuples K₀ (k + r)).obj L :=
  movedTuple (q := m + k) (Nat.le_add_left k m)
    (levelCentre (K := stageIndex K₀ (k + r))) t p

/-- **The move commutes with the transport to the next stage.** -/
theorem stageTupleMove_succ (r : ℕ) (L : SimplexCategoryᵒᵖ) (p : (stageTuples K₀ (k + r)).obj L)
    (t : Fin (L.unop.len + 1) → ℝ) :
    (stageTransport K₀ (k + r) (k + (r + 1))).app L (stageTupleMove K₀ r L p t) =
      stageTupleMove K₀ (r + 1) L ((stageTransport K₀ (k + r) (k + (r + 1))).app L p) t :=
  movedTuple_map_eqToHom (Nat.le_add_left k m) _ p t _ _ fun β _i hi =>
    (levelCentre_insertIndex β _ (Fin.val_cast _ β).symm (by omega)).symm

/-- **The move is natural in the simplex.** -/
theorem stageTupleMove_map (r : ℕ) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (stageTuples K₀ (k + r)).obj L) (t : Fin (L.unop.len + 1) → ℝ) :
    (stageTuples K₀ (k + r)).map f (stageTupleMove K₀ r L p t) =
      stageTupleMove K₀ r L' ((stageTuples K₀ (k + r)).map f p) (t ∘ f.unop.toOrderHom) :=
  movedTuple_spatial (Nat.le_add_left k m) _ t p f.unop.toOrderHom

/-- **At the beginning the tuples have not moved.** -/
theorem stageTupleMove_zero (r : ℕ) (L : SimplexCategoryᵒᵖ) (p : (stageTuples K₀ (k + r)).obj L) :
    stageTupleMove K₀ r L p (fun _ => 0) = p :=
  movedTuple_zero (Nat.le_add_left k m) _ p

end Stage

end HigherTangle.Bridge
