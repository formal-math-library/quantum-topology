import Canon.Lemmas.InfinityCat.Segal.StarSegal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionExtension

/-!
# Extension of maps along the legs of a decomposition

Let homotopies `h i` of maps from `L` to itself have a common start, and let their ends lie in a
simplicial subset `K`.  Let a further homotopy `m` run from this start to the identity.  A map on
`K` into a coCartesian fibration that makes these homotopies coCartesian extends to `L`, if objects
over the start are given by objects over the ends.

## Main results

* `SatakeTheory.exists_extension_of_legs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FieldTheoryResults.DefectTriple (hasMarkedExtensions_of_forall_vertex)

namespace SatakeTheory

variable {A S L Z : SSet.{u}} [Quasicategory S] [Quasicategory Z] {q : A ⟶ S} {n : ℕ}

/-- **Maps extend along the legs of a decomposition.** -/
theorem exists_extension_of_legs (hq : IsCoCartesianFibration q) {g : Star.{u} n ⊗ Z ⟶ S}
    (hg : ∀ z, IsStablyExtendable q (Star.points Star.leaf) Set.univ
      (lift (𝟙 _) (SSet.const z) ≫ g))
    {K : L.Subcomplex} {c : L ⟶ Z} {r : L ⟶ S} {s : L ⟶ L} {h : Fin n → (L ⊗ Δ[1] ⟶ L)}
    (hs : ∀ i, ι₀ ≫ h i = s) (hsr : s ≫ r = c ≫ lift (SSet.const (Star.centre n)) (𝟙 Z) ≫ g)
    (hr : ∀ i, h i ≫ r = c ▷ Δ[1] ≫ Star.alongRay g i)
    {e : Fin n → (L ⟶ (K : SSet.{u}))} (he : ∀ i, ι₁ ≫ h i = e i ≫ K.ι)
    {a : Fin n → ((K : SSet.{u}) ⊗ Δ[1] ⟶ K)} (ha : ∀ i, a i ≫ K.ι = K.ι ▷ Δ[1] ≫ h i)
    {m : L ⊗ Δ[1] ⟶ L} (hm₀ : ι₀ ≫ m = s) (hm₁ : ι₁ ≫ m = 𝟙 L)
    {b : (K : SSet.{u}) ⊗ Δ[1] ⟶ K} (hb : b ≫ K.ι = K.ι ▷ Δ[1] ≫ m)
    (f : (K : SSet.{u}) ⟶ A) (hf : f ≫ q = K.ι ≫ r)
    (hfa : ∀ i k, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a i ≫ f)))
    (hfb : ∀ k, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b ≫ f))) :
    ∃ F : L ⟶ A, K.ι ≫ F = f ∧ F ≫ q = r := by
  have := hq.1
  let K₀ := Star.points (Star.leaf.{u} (n := n))
  let φ := Star.desc s h hs
  have hφh : ∀ i, Star.alongRay φ i = h i := Star.ray_desc s h hs
  have hφ₀ : lift (SSet.const (Star.centre n)) (𝟙 L) ≫ φ = s := Star.centre_desc s h hs
  have ha₀ : ∀ i, ι₀ ≫ a i = ι₀ ≫ b := fun i => by
    rw [← cancel_mono K.ι, Category.assoc, Category.assoc, ha, hb, ι₀_comp_assoc, ι₀_comp_assoc, hs,
      hm₀]
  let φK := Star.desc (ι₀ ≫ b) a ha₀
  have hφKa : ∀ i, Star.alongRay φK i = a i := Star.ray_desc _ a ha₀
  have hφK₀ : lift (SSet.const (Star.centre n)) (𝟙 _) ≫ φK = ι₀ ≫ b := Star.centre_desc _ a ha₀
  have hφK : φK ≫ K.ι = Star.{u} n ◁ K.ι ≫ φ := by
    refine Star.hom_ext ?_ fun i => ?_
    · rw [reassoc_of% hφK₀, hb, ι₀_comp_assoc, hm₀, lift_whiskerLeft_assoc, Category.id_comp, ← hφ₀,
        comp_lift_assoc, comp_const, Category.comp_id]
    · refine (congrArg (· ≫ K.ι) (hφKa i)).trans ((ha i).trans ?_)
      rw [← hφh, lift_whiskerLeft_assoc, Star.alongRay, comp_lift_assoc, whiskerRight_snd_assoc,
        whiskerRight_fst]
  -- the family takes the part where the map is extended from to `K`
  have hmem : K₀.unionProd K ≤ K.preimage φ := by
    rintro Δ ⟨x, l⟩ hx
    change φ.app Δ (x, l) ∈ K.obj Δ
    rcases (Subcomplex.mem_unionProd_iff K₀ K _).1 hx with hl | hx
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app hφK Δ)
        ((x, ⟨l, hl⟩) : (Star.{u} n ⊗ (K : SSet.{u})).obj Δ)
      exact Set.mem_of_eq_of_mem this.symm (φK.app Δ (x, ⟨l, hl⟩)).2
    · obtain ⟨i, hi⟩ : ∃ i, x ∈ (Subcomplex.ofSimplex (Star.leaf.{u} i)).obj Δ := by
        simpa [K₀, Star.points, Subfunctor.iSup_obj] using hx
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
      obtain rfl : θ = SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
      have key : lift (SSet.const (Star.leaf i)) (𝟙 L) ≫ φ = e i ≫ K.ι := by
        rw [← Star.ι₁_alongRay, hφh, he]
      have := ConcreteCategory.congr_hom (NatTrans.congr_app key Δ) l
      have hx' : φ.app Δ (x, l) = ((e i).app Δ l).1 :=
        (congrArg (fun z => φ.app Δ (z, l)) hθ.symm).trans this
      exact Set.mem_of_eq_of_mem hx' ((e i).app Δ l).2
  let u : (K₀.unionProd K : SSet.{u}) ⟶ (K : SSet.{u}) :=
    Subcomplex.lift ((K₀.unionProd K).ι ≫ φ) (by
      rintro Δ _ ⟨x, rfl⟩
      exact hmem Δ x.2)
  have hu : u ≫ K.ι = (K₀.unionProd K).ι ≫ φ := Subcomplex.lift_ι _ _
  have hφr : φ ≫ r = Star.{u} n ◁ c ≫ g := by
    refine Star.hom_ext ?_ fun i => ?_
    · rw [reassoc_of% hφ₀, hsr, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
        comp_const, Category.comp_id]
    · refine (congrArg (· ≫ r) (hφh i)).trans ((hr i).trans ?_)
      rw [lift_whiskerLeft_assoc, Star.alongRay, comp_lift_assoc, whiskerRight_snd_assoc,
        whiskerRight_fst]
  obtain ⟨F, hF, hFq, -⟩ := hasMarkedExtensions_of_forall_vertex hq hg K c (u ≫ f)
    (by rw [Category.assoc, hf, reassoc_of% hu, hφr]) (by
      rintro ⟨⟨x, y⟩, hxy⟩ (⟨-, k, hk⟩ | h')
      · obtain rfl : y = L.σ 0 k := hk
        rcases Star.edge_cases x with ⟨x, rfl⟩ | ⟨i, rfl⟩
        · have hx : (x, k) ∈ (K₀.unionProd K).obj (op ⦋0⦌) := by
            have := (K₀.unionProd K).map (SimplexCategory.δ (0 : Fin 2)).op hxy
            refine Set.mem_of_eq_of_mem (Prod.ext ?_ ?_) this
            · exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) x).symm
            · exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) k).symm
          exact isCoCartesianEdge_app_σ hq.1 (u ≫ f) ⟨(x, k), hx⟩
        · have hk : k ∈ K.obj (op ⦋0⦌) := by
            rcases (Subcomplex.mem_unionProd_iff K₀ K _).1 hxy with hk | hx
            · exact Set.mem_of_eq_of_mem (δ_comp_σ_self_apply (i := (0 : Fin 1)) k).symm
                (K.map (SimplexCategory.δ (0 : Fin 2)).op hk)
            · obtain ⟨j, hj⟩ : ∃ j, (Star.rayEdge.{u} i).edge ∈
                  (Subcomplex.ofSimplex (Star.leaf.{u} j)).obj (op ⦋1⦌) := by
                simpa [K₀, Star.points, Subfunctor.iSup_obj] using hx
              obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hj
              exact absurd (congrArg (fun z => Star.vertexAt z 0) hθ) (Option.some_ne_none _)
          have h₁ := Star.component_alongRay φK i ⟨k, hk⟩
          rw [hφKa] at h₁
          refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hfa i ⟨k, hk⟩)
          rw [← Category.assoc, SSet.yonedaEquiv_comp, h₁]
          refine congrArg (fun z => f.app _ z) (Subtype.ext ?_)
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφK (op ⦋1⦌))
            (((Star.rayEdge i).edge, (K : SSet.{u}).σ 0 ⟨k, hk⟩) :
              (Star.{u} n ⊗ (K : SSet.{u})) _⦋1⦌)).symm
      · exact absurd h'.1 (Set.notMem_empty _))
  let x₀ := lift (SSet.const (Star.centre n)) (𝟙 L) ≫ F
  have hb₁ : ι₁ ≫ b = 𝟙 _ := by
    rw [← cancel_mono K.ι, Category.assoc, hb, ι₁_comp_assoc, hm₁, Category.comp_id,
      Category.id_comp]
  have hx₀ : ι₀ ≫ b ≫ f = K.ι ≫ x₀ := by
    ext Δ k
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ)
      ⟨((SSet.const (Star.centre n) : L ⟶ Star.{u} n).app Δ k.1, k.1),
        (Subcomplex.mem_unionProd_iff K₀ K _).2 (Or.inl k.2)⟩
    refine Eq.trans ?_ h₁.symm
    rw [← Category.assoc, ← hφK₀]
    refine congrArg (fun z => f.app Δ z) (Subtype.ext ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hφK Δ)
      (((SSet.const (Star.centre n) : (K : SSet.{u}) ⟶ Star.{u} n).app Δ k, k) :
        (Star.{u} n ⊗ (K : SSet.{u})).obj Δ)
  obtain ⟨G, hGq, hGK, -, -⟩ := hq.exists_coCartesian_homotopy_of_mono K.ι x₀ (m ≫ r) (b ≫ f)
    (by
      rw [reassoc_of% hm₀, hsr, Category.assoc, hFq, lift_whiskerLeft_assoc, comp_lift_assoc,
        comp_const, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, hf, reassoc_of% hb]) hx₀ hfb
  refine ⟨ι₁ ≫ G, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hGK, reassoc_of% hb₁]
  · rw [Category.assoc, hGq, reassoc_of% hm₁]

end SatakeTheory
