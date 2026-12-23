/-
Corresponding bands of two replacements from band closures.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandMap

/-!
# Band closures in a square

A band closure is a band between two discs in the sense of `IsBandGluing`.  Two band closures
with the same plan, in the surfaces of two replacements of one relative complex, correspond when
their bands and cuts are the same in the second complex and the first complex maps to the second.

## Main results

* `TuraevViro.Excision.IsBandClosure.isBandGluing`: a band closure glues a band.
* `TuraevViro.Excision.IsBandSquare.of_closures`: corresponding closures form a square.
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open PreAbstractSimplicialComplex RelativeComplex

variable {n₀ n₀' n n' nS nS' nR₀ nR mW mM₀ mM : ℕ} {ι₀ ι ι' α J : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₀' : PreAbstractSimplicialComplex (Fin n₀')} {P₀' : Set (Fin 3 → Fin n₀')}
  {v₀' : ι₀ → Fin n₀'}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {word : J → List α} {L : List α} {Pl : MergePlan word L}
  {U : DiscClosure K₀ P₀ v₀} {U' : DiscClosure K₀' P₀' v₀'}
  {T : DiscClosure K P v} {T' : DiscClosure K' P' v'}
  {a b : ι₀} {i : Fin n₀ → Fin n} {i' : Fin n₀' → Fin n'} {jD : ι → ι₀} {emb : α → K.Dart}
  {emb' : α → K'.Dart} {tri : J → K.OrdTriangle} {tri' : J → K'.OrdTriangle} {c : K.Dart}
  {c' : K'.Dart}

/-- **A band closure glues a band.** -/
theorem IsBandClosure.isBandGluing (h : IsBandClosure Pl U T a b i jD emb tri c) :
    IsBandGluing Pl U T a b jD emb tri h.dartMap h.keep h.edgeMap where
  ne := h.inr_ne
  isBand := h.band
  isMerged := h.isMerged
  orientation_eq := h.orientation_dartMap
  keep_triangle _ := ⟨_, rfl⟩
  disc_ne := h.disc_ne
  keep_disc j := h.keep_inr j _
  disc_cases d := or_iff_not_imp_left.2 fun ha => or_iff_not_imp_left.2 fun hb =>
    h.exists_disc d ha hb

variable {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
  {vS : ι' → Fin nS} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ι' → Fin nS'}
  {KR₀ : PreAbstractSimplicialComplex (Fin nR₀)} {KR : PreAbstractSimplicialComplex (Fin nR)}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex S S' LW QW}
  {M₀ : PreAbstractSimplicialComplex (Fin mM₀)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {e₀ : Fin nS → Fin n₀} {e₀' : Fin nS' → Fin n₀'} {q₀ : Fin n₀ → Fin mM₀}
  {q₀' : Fin n₀' → Fin mM₀} {g₀ : Fin mW → Fin mM₀}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM} {iR₀ : Fin nR₀ → Fin n₀} {iR₀' : Fin nR₀ → Fin n₀'}
  {iR : Fin nR → Fin n} {iR' : Fin nR → Fin n'}

/-- Darts at the same pair of vertices of a union have the same edge and orientation there. -/
theorem edge_orientation_eq_of_map {m : ℕ} {A : PreAbstractSimplicialComplex (Fin n)}
    {B : PreAbstractSimplicialComplex (Fin n')} {D : PreAbstractSimplicialComplex (Fin m)}
    {f : Fin n → Fin m} {f' : Fin n' → Fin m} (hf : StrictMono f) (hf' : StrictMono f')
    (hA : ∀ s ∈ A.faces, s.image f ∈ D.faces) (hB : ∀ s ∈ B.faces, s.image f' ∈ D.faces)
    {d : A.Dart} {d' : B.Dart} (h₁ : f d.1.1 = f' d'.1.1) (h₂ : f d.1.2 = f' d'.1.2) :
    mapEdge f hf hA (Dart.edge d) = mapEdge f' hf' hB (Dart.edge d') ∧
      decide (d.1.2 < d.1.1) = decide (d'.1.2 < d'.1.1) := by
  have hlt : d.1.1 < d.1.2 ↔ d'.1.1 < d'.1.2 := by
    rw [← hf.lt_iff_lt, ← hf'.lt_iff_lt, h₁, h₂]
  have hgt : d.1.2 < d.1.1 ↔ d'.1.2 < d'.1.1 := by
    rw [← hf.lt_iff_lt, ← hf'.lt_iff_lt, h₁, h₂]
  have hpos : ∀ {N : ℕ} {X : PreAbstractSimplicialComplex (Fin N)} (x : X.Dart),
      x.1.1 < x.1.2 → (Dart.edge x).1 = x.1 := fun x hx => congrArg Subtype.val (dif_pos hx)
  have hneg : ∀ {N : ℕ} {X : PreAbstractSimplicialComplex (Fin N)} (x : X.Dart),
      ¬ x.1.1 < x.1.2 → (Dart.edge x).1 = (x.1.2, x.1.1) := fun x hx =>
    congrArg Subtype.val (dif_neg hx)
  refine ⟨Subtype.ext ?_, decide_eq_decide.2 hgt⟩
  show (f (Dart.edge d).1.1, f (Dart.edge d).1.2) = (f' (Dart.edge d').1.1, f' (Dart.edge d').1.2)
  by_cases hd : d.1.1 < d.1.2
  · rw [hpos d hd, hpos d' (hlt.1 hd)]
    exact Prod.ext h₁ h₂
  · rw [hneg d hd, hneg d' fun hd' => hd (hlt.2 hd')]
    exact Prod.ext h₂ h₁

/-- **Corresponding band closures form a square.** -/
theorem IsBandSquare.of_closures {h₀ : IsReplacement W U U' M₀ e₀ e₀' q₀ q₀' g₀}
    (hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀') {h : IsReplacement W T T' M e e' q q' g}
    (hk : IsKeptPart h KR iR iR') (hc : IsBandClosure Pl U T a b i jD emb tri c)
    (hc' : IsBandClosure Pl U' T' a b i' jD emb' tri' c') {cellR : J → KR.OrdTriangle}
    (htri : ∀ x, tri x = mapTriangle iR hk.strictMono_left hk.image_left_mem (cellR x))
    (htri' : ∀ x, tri' x = mapTriangle iR' hk.strictMono_right hk.image_right_mem (cellR x))
    {p : Fin mM₀ → Fin mM} (hp : StrictMono p) (hq : ∀ x, q (i x) = p (q₀ x))
    (hq' : ∀ x, q' (i' x) = p (q₀' x)) (hg : ∀ x, g x = p (g₀ x))
    (he : ∀ x, e x = i (e₀ x)) (he' : ∀ x, e' x = i' (e₀' x))
    {iK : Fin nR₀ → Fin nR} (hiK : StrictMono iK) (hKR : ∀ s ∈ KR₀.faces, s.image iK ∈ KR.faces)
    (hR : ∀ x, i (iR₀ x) = iR (iK x)) (hR' : ∀ x, i' (iR₀' x) = iR' (iK x))
    (hcut : q c.1.1 = q' c'.1.1 ∧ q c.1.2 = q' c'.1.2)
    (hemb : ∀ y, q (emb y).1.1 = q' (emb' y).1.1 ∧ q (emb y).1.2 = q' (emb' y).1.2) :
    ∃ (hpm : ∀ s ∈ M₀.faces, s.image p ∈ M.faces),
      IsBandSquare h₀ hk₀ h hk Pl a b jD emb emb' cellR hc.dartMap hc'.dartMap hc.keep hc'.keep
        hc.edgeMap hc'.edgeMap (mapEdge p hp hpm) := by
  have hpm : ∀ s ∈ M₀.faces, s.image p ∈ M.faces := fun s hs => by
    rcases (h₀.source_pushout.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · refine (h.source_pushout.faces_iff _).2 (Or.inl ⟨_, hc.image_mem t ht, ?_⟩)
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => hq x
    · refine (h.source_pushout.faces_iff _).2 (Or.inr ⟨t, ht, ?_⟩)
      rw [Finset.image_image]
      exact Finset.image_congr fun x _ => hg x
  refine ⟨hpm, ?_⟩
  obtain rfl : tri = fun x => mapTriangle iR hk.strictMono_left hk.image_left_mem (cellR x) :=
    funext htri
  obtain rfl : tri' = fun x => mapTriangle iR' hk.strictMono_right hk.image_right_mem (cellR x) :=
    funext htri'
  exact {
    left := hc.isBandGluing
    right := hc'.isBandGluing
    injective := mapEdge_injective _ _ _
    edge_inner := fun s => Subtype.ext (Prod.ext (hg _).symm (hg _).symm)
    edge_left := fun s => Subtype.ext (Prod.ext (hq _) (hq _))
    edge_right := fun s => Subtype.ext (Prod.ext (hq' _) (hq' _))
    edge_cut := (edge_orientation_eq_of_map h.source_pushout.strictMono_inl
      h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
      h.target_pushout.image_inl_mem hcut.1 hcut.2).1
    edge_band := fun y => (edge_orientation_eq_of_map h.source_pushout.strictMono_inl
      h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
      h.target_pushout.image_inl_mem (hemb y).1 (hemb y).2).1
    mem_range_edge := fun s => by
      rcases h.source_pushout.mem_range_edge s with ⟨u, rfl⟩ | ⟨u, rfl⟩
      exacts [Or.inr ⟨u, rfl⟩, Or.inl ⟨h₀.source_pushout.inrEdge u,
        Subtype.ext (Prod.ext (hg _).symm (hg _).symm)⟩]
    orientation_band := fun y => (edge_orientation_eq_of_map h.source_pushout.strictMono_inl
      h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
      h.target_pushout.image_inl_mem (hemb y).1 (hemb y).2).2
    keep_kept := fun t => ⟨mapTriangle iK hiK hKR t,
      congrArg Sum.inl (Subtype.ext (Prod.ext (hR _) (Prod.ext (hR _) (hR _)))),
      congrArg Sum.inl (Subtype.ext (Prod.ext (hR' _) (Prod.ext (hR' _) (hR' _))))⟩
    keep_part := fun t =>
      congrArg Sum.inl (Subtype.ext (Prod.ext (he _).symm (Prod.ext (he _).symm (he _).symm)))
    keep_part' := fun t =>
      congrArg Sum.inl (Subtype.ext (Prod.ext (he' _).symm (Prod.ext (he' _).symm (he' _).symm)))
    orientation_part := fun t => by
      rw [he, he, he]
      exact hc.orientation (mapTriangle e₀ h₀.source_pushout.strictMono_left
        h₀.source_pushout.image_left_mem t)
    orientation_part' := fun t => by
      rw [he', he', he']
      exact hc'.orientation (mapTriangle e₀' h₀.target_pushout.strictMono_left
        h₀.target_pushout.image_left_mem t) }

end TuraevViro.Excision
