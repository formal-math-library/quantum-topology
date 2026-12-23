import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Collar.Proofs.Product
import Canon.Lemmas.Supplements.CobordismAction.PictureProduct

/-!
# The base change of a family over the strand region to a bordism with a picture

A picture is a map from a part of a framed bordism to the region of the strands of a cell.  Let `U`
be a framed family over this region which is constant outside a core `C`: the graph of a framing of
a manifold whose points have a place in the region instead of times.  The points of a bordism with
a picture together with the points of `U` over their images form a manifold.  A vector of the
bordism enters the framing of `U` through its value in the framing of the bordism, so the new graph
only depends on the two graphs and on the set of the picture.

This construction commutes with changes of the parameter, with the choice of intervals and with
unions, and it takes products with cones to products with cones.

## Main definitions

* `Supplements.baseChange`: the graph of the base change.

## Main results

* `Supplements.baseChange_preimage`, `Supplements.baseChange_inter`,
  `Supplements.baseChange_gamma`: the naturality.
* `Supplements.hasCones_baseChange`: the cones.
-/

open Bundle HigherBord HigherFusion CobordismSingularities CobordismSingularities.Collar

noncomputable section

namespace Supplements

variable {l l' : ℕ} {F X : Type} {V : X → Type}

/-- The images of a point only depend on the picture at this point. -/
theorem isImageOutside_congr {P : Set (PicturePoint l)} {P' : Set (PicturePoint l')}
    {C : Set (Fin 3 → ℝ)} {x : TotalInf 3 l} {x' : TotalInf 3 l'}
    (h : ∀ u, (x, u) ∈ P ↔ (x', u) ∈ P') (q : Fin 3 → ℝ) :
    IsImageOutside P C x q ↔ IsImageOutside P' C x' q :=
  or_congr (exists_congr fun _ => h _)
    (and_congr_left fun _ => forall_congr' fun u => not_congr (h u))

/-- The base change of the graph `U` of a family over the strand region, constant outside `C`, to
the manifold with graph `G` and picture `P`: the points of `U` over the image of a point of the
manifold are added to it, and the vectors of `U` over the frame value of a vector of the manifold
are added to this vector.  The positions of the manifold are placed in the coordinates `ι`. -/
def baseChange (ι : ℕ → ℕ) (C : Set (Fin 3 → ℝ)) (U : Set (GraphInf F V 3 l))
    (G : Set (FramedGraph l)) (P : Set (PicturePoint l)) : Set (GraphInf F V 3 l) :=
  {z | ∃ zM ∈ G, ∃ zU ∈ U, IsImageOutside P C zM.1.1 zU.1.1.2.1 ∧ zU.1.1.2.2 = zM.1.1.2.2 ∧
    zU.1.2.2 = frameValue zM ∧ z.1.1 = (push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2) ∧
    z.1.2 = (push ι zM.1.2.1 + zU.1.2.1, zM.1.2.2) ∧ z.2 = zU.2}

variable {ι : ℕ → ℕ} {C : Set (Fin 3 → ℝ)} {U : Set (GraphInf F V 3 l)}
  {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}

/-- The base change commutes with changes of the parameter. -/
theorem baseChange_preimage (f : Fin (l' + 1) → Fin (l + 1)) :
    baseChange ι C (GraphInf.map f ⁻¹' U) (GraphInf.map f ⁻¹' G)
      {z | (TotalInf.map f z.1, z.2) ∈ P} = GraphInf.map f ⁻¹' baseChange ι C U G P := by
  have key : ∀ (x : TotalInf 3 l') (q : Fin 3 → ℝ),
      IsImageOutside {z | (TotalInf.map f z.1, z.2) ∈ P} C x q ↔
        IsImageOutside P C (TotalInf.map f x) q := fun x q =>
    isImageOutside_congr (fun _ => Iff.rfl) q
  ext z
  constructor
  · rintro ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨_, hM, _, hU, (key _ _).1 h₁, congrArg (ExtSimplex.map f) h₂, h₃,
      congrArg (TotalInf.map f) h₄, h₅, h₆⟩
  · rintro ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩
    have e₁ : z.1.1.1 = push ι zM.1.1.1 + zU.1.1.1 := congrArg (fun y : TotalInf 3 l => y.1) h₄
    have e₂ : (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) = zM.1.1.2 :=
      congrArg (fun y : TotalInf 3 l => y.2) h₄
    have hM' : GraphInf.map f (((zM.1.1.1, z.1.1.2), zM.1.2), zM.2) = zM :=
      Prod.ext (Prod.ext (Prod.ext rfl e₂) rfl) rfl
    have hU' : GraphInf.map f (((zU.1.1.1, (zU.1.1.2.1, z.1.1.2.2)), zU.1.2), zU.2) = zU :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl ((congrArg Prod.snd e₂).trans h₂.symm)))
        rfl) rfl
    refine ⟨(((zM.1.1.1, z.1.1.2), zM.1.2), zM.2), ?_,
      (((zU.1.1.1, (zU.1.1.2.1, z.1.1.2.2)), zU.1.2), zU.2), ?_, ?_, rfl, h₃, Prod.ext e₁ rfl,
      h₅, h₆⟩
    · rw [Set.mem_preimage, hM']
      exact hM
    · rw [Set.mem_preimage, hU']
      exact hU
    · rw [key, show TotalInf.map f (zM.1.1.1, z.1.1.2) = zM.1.1 from congrArg (fun y => y.1.1) hM']
      exact h₁

/-- The base change commutes with cutting down in the times and the parameter. -/
theorem baseChange_inter (B : Set ((Fin 3 → ℝ) × ExtSimplex l)) :
    baseChange ι C U (G ∩ {z | z.1.1.2 ∈ B}) (P ∩ {z | z.1.2 ∈ B}) =
      baseChange ι C U G P ∩ {z | z.1.1.2 ∈ B} := by
  have key : ∀ x : TotalInf 3 l, x.2 ∈ B → ∀ q,
      IsImageOutside (P ∩ {z | z.1.2 ∈ B}) C x q ↔ IsImageOutside P C x q := fun x hx q =>
    isImageOutside_congr (fun u => and_iff_left hx) q
  ext z
  constructor
  · rintro ⟨zM, ⟨hM, hB⟩, zU, hU, h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨⟨zM, hM, zU, hU, (key _ hB _).1 h₁, h₂, h₃, h₄, h₅⟩, ?_⟩
    rw [Set.mem_ofPred_eq, h₄]
    exact hB
  · rintro ⟨⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅⟩, hB⟩
    rw [Set.mem_ofPred_eq, h₄] at hB
    exact ⟨zM, ⟨hM, hB⟩, zU, hU, (key zM.1.1 hB _).2 h₁, h₂, h₃, h₄, h₅⟩

/-- The base change commutes with unions of manifolds with pictures when no picture has points over
the other manifolds. -/
theorem baseChange_iUnion {κ : Sort*} {G : κ → Set (FramedGraph l)} {P : κ → Set (PicturePoint l)}
    (h : ∀ β β', ∀ z ∈ G β, ∀ u, (z.1.1, u) ∈ P β' → (z.1.1, u) ∈ P β) :
    baseChange ι C U (⋃ β, G β) (⋃ β, P β) = ⋃ β, baseChange ι C U (G β) (P β) := by
  have key : ∀ β, ∀ z ∈ G β, ∀ q,
      IsImageOutside (⋃ β, P β) C z.1.1 q ↔ IsImageOutside (P β) C z.1.1 q := fun β z hz q =>
    isImageOutside_congr (fun u => ⟨fun hu => by
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hu
      exact h β β' z hz u hβ', fun hu => Set.mem_iUnion.2 ⟨β, hu⟩⟩) q
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨zM, hM, zU, hU, h₁, h'⟩
    obtain ⟨β, hM⟩ := Set.mem_iUnion.1 hM
    exact ⟨β, zM, hM, zU, hU, (key β zM hM _).1 h₁, h'⟩
  · rintro ⟨β, zM, hM, zU, hU, h₁, h'⟩
    exact ⟨zM, Set.mem_iUnion.2 ⟨β, hM⟩, zU, hU, (key β zM hM _).2 h₁, h'⟩

/-- The base change commutes with the action of pointed maps. -/
theorem baseChange_gamma {J : Cell} {m m' : ℕ} {k : Fin 3 → ℕ} (q : PictureTuple J m k l)
    (f : Fin (m + 1) → Fin (m' + 1)) (b : Fin m') :
    baseChange ι C U ((q.gamma f).1.2.1.1.2 b) ((q.gamma f).1.2.2 b) =
      ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ),
        baseChange ι C U (q.1.2.1.1.2 β) (q.1.2.2 β) := by
  have key : ∀ β β' : Fin m, ∀ z ∈ q.1.2.1.1.2 β, ∀ u, (z.1.1, u) ∈ q.1.2.2 β' → β' = β :=
    fun β β' z hz u hu => by
      by_contra hne
      exact Set.disjoint_left.1 (q.1.2.1.2.2 hne) ((q.2 β').support _ hu) ⟨z, hz, rfl⟩
  refine (baseChange_iUnion fun β β' z hz u hu => ?_).trans
    (Set.iUnion_congr fun β => baseChange_iUnion fun _ _ _ _ _ hu => hu)
  obtain ⟨hβ, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨hβ', hu⟩ := Set.mem_iUnion.1 hu
  obtain rfl := key β β' z hz u hu
  exact Set.mem_iUnion.2 ⟨hβ, hu⟩

section Cones

variable {k m : ℕ} {X : SingularityShape 3 k}

/-- The base change of a product with cones is the product of the base change with the cones. -/
theorem coneGraph_baseChange (i : Fin k) (j : Fin ((i : ℕ) + 1)) (U : Set (X.Graph i.succ l)) :
    X.coneGraph i j (baseChange ι C U G P) = baseChange ι C (X.coneGraph i j U) G P := by
  ext z
  constructor
  · rintro ⟨zS, ⟨zM, hM, zU, hU, h₁, h₂, h₃, h₄, h₅, h₆⟩, zE, hE, a, b, ha, e₁, e₂, e₃, e₄⟩
    refine ⟨zM, hM, (((Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 + zU.1.1.1, zU.1.1.2),
      (Pi.single (radialCoord k i) b + linkEmb k i zE.1.2.1 + zU.1.2.1, zU.1.2.2)), zE.2),
      ⟨zU, hU, zE, ?_, a, b, ha, rfl, rfl, ?_, rfl⟩, h₁, h₂, h₃, ?_, ?_, e₄⟩
    · exact h₆ ▸ hE
    · exact h₆ ▸ e₃
    · rw [e₁, h₄]
      exact Prod.ext (add_left_comm _ _ _) rfl
    · rw [e₂, h₅]
      exact Prod.ext (add_left_comm _ _ _) rfl
  · rintro ⟨zM, hM, zS, ⟨zU, hU, zE, hE, a, b, ha, e₁, e₂, e₃, e₄⟩, h₁, h₂, h₃, h₄, h₅, h₆⟩
    have e₅ : zS.1.1.2 = zU.1.1.2 := (congrArg Prod.snd e₁ :)
    refine ⟨(((push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2), (push ι zM.1.2.1 + zU.1.2.1, zM.1.2.2)),
      zU.2), ⟨zM, hM, zU, hU, e₅ ▸ h₁, e₅ ▸ h₂, (congrArg Prod.snd e₂).symm.trans h₃, rfl, rfl,
      rfl⟩, zE, hE, a, b, ha, ?_, ?_, e₃, h₆.trans e₄⟩
    · rw [h₄, e₁]
      exact Prod.ext (add_left_comm _ _ _) rfl
    · rw [h₅, e₂]
      exact Prod.ext (add_left_comm _ _ _) rfl

/-- Where a graph over the strand region is a product with the cones on the links, its base changes
are, when the positions of the manifolds are placed behind the radial coordinates.  The graph only
needs cones over a set `R` that contains the images of the points of the manifold. -/
theorem mem_baseChange_iff_coneGraph (hι : ∀ p, k ≤ ι p) {R : Set ((Fin 3 → ℝ) × ExtSimplex l)}
    {U : ∀ j : Fin (k + 1), Set (X.Graph j l)} {i : Fin k} {j : Fin ((i : ℕ) + 1)} {ε : ℝ}
    (h : ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, z.1.1.2 ∈ R →
      z.1.1.1 (radialCoord k i) < ε →
        (z ∈ U (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔ z ∈ X.coneGraph i j (U i.succ)))
    (hR : ∀ z ∈ G, ∀ q, IsImageOutside P C z.1.1 q → (q, z.1.1.2.2) ∈ R)
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z.1.1.1 (radialCoord k i) < ε) :
    z ∈ baseChange ι C (U (j.castLE (Nat.succ_le_succ i.isLt.le))) G P ↔
      z ∈ X.coneGraph i j (baseChange ι C (U i.succ) G P) := by
  rw [coneGraph_baseChange]
  have key : ∀ zU : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, ∀ zM : FramedGraph l,
      z.1.1 = (push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2) → zU.1.1.1 (radialCoord k i) < ε :=
    fun zU zM h₄ => by
      have hr : push ι zM.1.1.1 (radialCoord k i) = 0 :=
        Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => by
          have h₁ := hι q
          have h₂ := i.isLt
          rw [hq, radialCoord] at h₁
          omega
      rw [h₄] at hz
      simpa [hr] using hz
  have hzR : ∀ zU : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, ∀ zM ∈ G,
      IsImageOutside P C zM.1.1 zU.1.1.2.1 → zU.1.1.2.2 = zM.1.1.2.2 → zU.1.1.2 ∈ R :=
    fun zU zM hM h₁ h₂ => (Prod.ext rfl h₂ : zU.1.1.2 = (_, zM.1.1.2.2)) ▸ hR zM hM _ h₁
  constructor
  · rintro ⟨zM, hM, zU, hzU, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨zM, hM, zU, (h zU (hzR zU zM hM h₁ h₂) (key zU zM h₄)).1 hzU, h₁, h₂, h₃, h₄, h₅⟩
  · rintro ⟨zM, hM, zU, hzU, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨zM, hM, zU, (h zU (hzR zU zM hM h₁ h₂) (key zU zM h₄)).2 hzU, h₁, h₂, h₃, h₄, h₅⟩

/-- When the positions of the manifolds are placed in coordinates that every stratum may use, the
base changes of graphs with cones have cones.  The graphs only need cones over a set `R` that
contains the images of the points of the manifolds. -/
theorem hasCones_baseChange {K : Fin 3 → ℕ} (I : ∀ d : Fin 3, IntSimplex (K d) l)
    {U : ∀ j : Fin (k + 1), Set (X.Graph j l)} (hι : ∀ p, k ≤ ι p ∧ 2 ^ k ∣ ι p - k + 1)
    (hU : ∀ j, ∀ z ∈ U j, ∀ p ∉ stratumCoords k (j : ℕ), z.1.1.1 p = 0 ∧ z.1.2.1 p = 0)
    {R : Set ((Fin 3 → ℝ) × ExtSimplex l)}
    (hcone : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), ∃ ε : ℝ, 0 < ε ∧
      ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l, z.1.1.2 ∈ R →
        z.1.1.1 (radialCoord k i) < ε →
          (z ∈ U (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔ z ∈ X.coneGraph i j (U i.succ)))
    {G : Fin m → Set (FramedGraph l)} {P : Fin m → Set (PicturePoint l)}
    (hR : ∀ β, ∀ z ∈ G β, ∀ q, IsImageOutside (P β) C z.1.1 q → (q, z.1.1.2.2) ∈ R) :
    X.HasCones I fun j β => baseChange ι C (U j) (G β) (P β) := by
  refine ⟨fun j β z hz p hp => ?_, fun i j β => ?_⟩
  · obtain ⟨zM, -, zU, hzU, -, -, -, h₄, h₅, -⟩ := hz
    have hp' : ∀ v : ℕ → ℝ, push ι v p = 0 := fun v =>
      Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hp (Or.inr (hq ▸
        ⟨(hι q).1, (pow_dvd_pow 2 (Nat.lt_succ_iff.1 j.isLt)).trans (hι q).2⟩))
    obtain ⟨e₁, e₂⟩ := hU j zU hzU p hp
    rw [h₄, h₅]
    exact ⟨by simp [hp', e₁], by simp [hp', e₂]⟩
  · obtain ⟨ε, hε, h⟩ := hcone i j
    exact ⟨fun _ => ε, continuousOn_const, fun _ _ => hε, fun z hz =>
      mem_baseChange_iff_coneGraph (fun p => (hι p).1) h (hR β) hz⟩

end Cones

end Supplements
